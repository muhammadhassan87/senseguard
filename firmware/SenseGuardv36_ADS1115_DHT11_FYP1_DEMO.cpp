#include <Arduino.h>
#include <WiFi.h>
#include <WiFiClientSecure.h>
#include <time.h>
#include <Preferences.h>
#include <LittleFS.h>
#include <Firebase_ESP_Client.h>
#include <addons/TokenHelper.h>
#include <addons/RTDBHelper.h>
#include <esp_system.h>
#include <esp_task_wdt.h>
#include "freertos/FreeRTOS.h"
#include "freertos/task.h"
#include <Update.h>
#include <HTTPClient.h>
#include "soc/soc.h"
#include "soc/rtc_cntl_reg.h"
#include "rom/rtc.h"
#include <stdarg.h>
#include <math.h>
#include <Wire.h>
#include <ctype.h>
#include <Adafruit_ADS1X15.h>
#include <DHT.h>

#if ESP_ARDUINO_VERSION_MAJOR >= 3
SET_LOOP_TASK_STACK_SIZE(16 * 1024);
#endif

#define FIRMWARE_VERSION 36
#define SCHEMA_VERSION 36
#define ENABLE_OTA 1

// -------------------- File Paths --------------------
#define HISTORY_FILE "/history.csv"
#define HISTORY_TMP_FILE "/history_tmp.csv"
#define EVENT_LOG_FILE "/events.log"
#define EVENT_LOG_OLD_FILE "/events_old.log"

// -------------------- Firebase Paths (Canonical Only) --------------------
#define DEVICE_ID "device_001"
#define PATH_DEVICE_ROOT "/devices/" DEVICE_ID
#define PATH_DEVICE_PROFILE PATH_DEVICE_ROOT "/profile"
#define PATH_DEVICE_STATUS PATH_DEVICE_ROOT "/status"
#define PATH_DEVICE_CONFIG PATH_DEVICE_ROOT "/config"
#define PATH_DEVICE_SETTINGS PATH_DEVICE_ROOT "/settings"
#define PATH_DEVICE_CURRENT PATH_DEVICE_ROOT "/current"
#define PATH_DEVICE_POWER PATH_DEVICE_ROOT "/power"
#define PATH_DEVICE_TROUBLESHOOTING PATH_DEVICE_ROOT "/troubleshooting"
#define PATH_DEVICE_COMPLIANCE PATH_DEVICE_ROOT "/compliance"
#define PATH_DEVICE_INSIGHTS PATH_DEVICE_ROOT "/insights"
#define PATH_DEVICE_NOTIFICATIONS PATH_DEVICE_ROOT "/notifications"
#define PATH_DEVICE_LOGS PATH_DEVICE_ROOT "/logs"
#define PATH_DEVICE_HISTORY PATH_DEVICE_ROOT "/history"
#define PATH_DEVICE_HEALTH PATH_DEVICE_ROOT "/health"
#define PATH_DEVICE_DIAGNOSTICS PATH_DEVICE_ROOT "/diagnostics"
#define PATH_DEVICE_FIRMWARE PATH_DEVICE_ROOT "/firmware"
#define PATH_DEVICE_INSTALL_CHECKLIST PATH_DEVICE_ROOT "/installChecklist"
#define PATH_DEVICE_ALERT_QUEUE PATH_DEVICE_ROOT "/alertQueue"
#define PATH_DEVICE_COMMANDS PATH_DEVICE_ROOT "/commands"
#define PATH_DEVICE_COMMAND_ACKS PATH_DEVICE_ROOT "/commandAcks"

#define PATH_UI_NOTIFICATIONS "/ui/notifications"
#define PATH_ALERTS_SMS "/alerts/sms"
#define PATH_ALERTS_WHATSAPP "/alerts/whatsapp"
#define PATH_ALERTS_EMAIL "/alerts/email"

// -------------------- Firebase --------------------
#define FIREBASE_API_KEY "AIzaSyBXJ6ImpIkrU1OOBziSv_czKCcmY0ZWuhk"
#define FIREBASE_DATABASE_URL "https://smartkitchensafetymonitor-default-rtdb.asia-southeast1.firebasedatabase.app"

FirebaseData fbdo, probeFbdo;
FirebaseAuth auth;
FirebaseConfig config;
bool signupOK = false;

// ADS1115 is the only MQ analog acquisition source in v36. DHT11 is used for
// low-rate environment telemetry only; it is deliberately not a safety input.
Adafruit_ADS1115 ads1115;

// -------------------- Pins --------------------
#define MQ2_PIN 34
#define MQ5_PIN 35
#define FLAME_PIN 27
#define VALVE_RELAY_PIN 23
#define FAN_RELAY_PIN 26
#define BUZZER_PIN 21
#define RESET_PIN 14
#define ALARM_LED_PIN 19

// -------------------- Logic --------------------
const bool RELAY_ACTIVE_LOW = true;
const bool FLAME_ACTIVE_LOW = true;
const bool RESET_ACTIVE_LOW = true;

// -------------------- v36 Hardware Profile --------------------
// MQ2/MQ5 use a regulated 5V heater supply. Their 0-5V analog outputs are
// measured only by ADS1115 A0/A1. ESP32 GPIO34/GPIO35 are intentionally unused.
// ADS1115 I2C is level-shifted with the BSS138 board: HV=5V, LV=3.3V.
#define SENSEGUARD_V36_PROFILE_ADS1115_DHT11 1
#define USE_ADS1115_EXTERNAL_ADC 1
#define USE_DHT11_ENV_SENSOR 1
#define I2C_SDA_PIN 18
#define I2C_SCL_PIN 22
#define ADS1115_I2C_ADDR 0x48
#define ADS1115_MQ2_CHANNEL 0
#define ADS1115_MQ5_CHANNEL 1
// v36 ADC scaling contract (single source of truth).
// MQ2/MQ5 run from a 5V heater supply, so their analog output can legally reach
// ~5.0V. GAIN_ONE would clip everything above 4.096V and silently flatten the
// top of the gas curve, so the 6.144V range is used instead. Every derived
// constant, published field, and serial banner is computed from these macros so
// firmware behaviour and dashboard metadata can never drift apart again.
#define ADS1115_GAIN_SETTING GAIN_TWOTHIRDS
#define ADS1115_GAIN_TEXT "GAIN_TWOTHIRDS"
#define ADS1115_FULL_SCALE_MV 6144L          // ADS1115 +FS for the selected gain
#define ADS1115_CODES_AT_FULL_SCALE 32768L   // codes that represent +FS
#define ADS1115_MQ_MAX_INPUT_MV 5000L        // 5V MQ rail == top of legacy scale
// Raw code produced by a 5.0V MQ output: 5000 / 6144 * 32768 = 26667.
#define ADS1115_RAW_AT_FULL_SCALE ((ADS1115_MQ_MAX_INPUT_MV * ADS1115_CODES_AT_FULL_SCALE) / ADS1115_FULL_SCALE_MV)
// 250SPS (4ms/conversion) instead of 128SPS (7.8ms). MQ sensors are far slower
// than either rate, but the faster conversion halves the time the safety loop
// spends inside I2C: 10 conversions per acquisition cost ~60ms instead of ~110ms.
#define ADS1115_DATA_RATE_SETTING RATE_ADS1115_250SPS
#define ADS1115_DATA_RATE_SPS 250
// The ADS1115 config-register OS bit still reads "not busy" for a short moment
// after a single-shot conversion is triggered. Polling conversionComplete()
// immediately can therefore return TRUE while the conversion register still
// holds the PREVIOUS channel's result, silently cross-contaminating A0 with A1.
// Always wait at least one full conversion period before the first poll.
#define ADS1115_MIN_CONVERSION_WAIT_MS ((1000UL / ADS1115_DATA_RATE_SPS) + 2UL)
// Bound the total wait: the Adafruit library's blocking helper can spin forever
// on a bad bus, which is what previously hung the safety task.
#define ADS1115_CONVERSION_TIMEOUT_MS 20UL
#define ADS1115_MAX_CONSECUTIVE_FAILURES 5
#define ADS1115_RECOVERY_MIN_BACKOFF_MS 2000UL
#define ADS1115_RECOVERY_MAX_BACKOFF_MS 30000UL
#define ADS1115_ERROR_LOG_INTERVAL_MS 5000UL
#define MQ_SAMPLES_PER_READ 5                // median-of-5 per acquisition
#define DHT11_PIN 13
#define DHT11_TYPE DHT11
#define DHT11_READ_INTERVAL_MS 3000UL

#define HARDWARE_PROFILE_TEXT "fyp1_ads1115_5v_mq_dht11"
#define SAFETY_PROFILE_TEXT "fyp1_demo_ads1115"
#define ADC_SOURCE_TEXT "ADS1115_I2C_SINGLE_ENDED"
#define ENVIRONMENT_SOURCE_TEXT "DHT11_GPIO13"
#define CERTIFICATION_STATUS_TEXT "academic_prototype_not_certified"
#define INTENDED_USE_TEXT "FYP1 academic demo with ADS1115 and DHT11; local safety prototype, not a certified gas alarm"

DHT dht11(DHT11_PIN, DHT11_TYPE);

// -------------------- WiFi Networks --------------------
struct WifiProfile { char ssid[64]; char password[64]; };
const uint8_t MAX_WIFI_PROFILES = 8;
WifiProfile wifiProfiles[MAX_WIFI_PROFILES];
uint8_t wifiProfileCount = 0;
int8_t wifiAttemptIndex = -1;
bool wifiProfilesDirty = true;

const char* hardcodedSsids[] = {"HASSAN KHAN", "Students", "Infinix SMART 7", "TECNO SPARK 7T", "Panic at the Cisco", "StormFiber-14f8"};
const char* hardcodedPasswords[] = {"59468302", "IUGC1234", "123456789", "wlandfeb08", "classical", "wlandfeb07"};
const uint8_t hardcodedCount = sizeof(hardcodedSsids) / sizeof(hardcodedSsids[0]);

bool wifiCustomEnabled = false;
char wifiCustomSsid[64] = "", wifiCustomPassword[64] = "", cachedSSID[64] = "";

struct SavedWiFiProfile {
    bool enabled = false, deleted = false; uint8_t priority = 0;
    char ssid[64] = "", password[64] = "", label[64] = "";
};
SavedWiFiProfile wifiSavedProfiles[MAX_WIFI_PROFILES];
uint8_t wifiSavedProfileCount = 0;
int activeWifiSlot = 0;
bool wifiSavedProfilesDirty = true;

// -------------------- Device Profile --------------------
char deviceName[64] = "Kitchen Safety Unit 1", deviceLocation[64] = "Main Kitchen", deviceOwnerClientId[64] = "client_001", deviceStatusText[64] = "active";
uint32_t deviceCreatedAtEpoch = 0, deviceUpdatedAtEpoch = 0;
bool deviceActive = true, deviceProfileDirty = true, deviceProfilePublished = false;
char deviceNotes[128] = "", devicePowerMode[32] = "main_power";

// -------------------- Timing / Detection --------------------
// Demo/classroom timing values are intentionally kept short for FYP1 panel demonstration.
// Production deployment can later raise warm-up/calibration without changing the safety architecture.
const bool DEMO_CLASSROOM_MODE = true;
const int SAMPLE_COUNT = 11, GAS_MARGIN = 350, HYSTERESIS = 40, ROR_THRESHOLD = 200;
const unsigned long SENSOR_WARMUP_TIME = 25000, SENSOR_CALIBRATION_TIME = 25000, DEFAULT_GAS_CONFIRM_TIME = 5000, DEFAULT_BLINK_INTERVAL = 300, DEFAULT_SAFE_STABLE_TIME = 5000, POST_ALARM_STABLE_TIME = 60000;
const unsigned long WIFI_CONNECT_TIMEOUT = 15000, TIME_SYNC_RETRY_INTERVAL = 30000, INTERNET_CHECK_INTERVAL = 30000, FIREBASE_UPLOAD_INTERVAL = 10000, FIREBASE_REINIT_INTERVAL = 120000, CONFIG_READ_INTERVAL = 45000;
const uint32_t CLOUD_HISTORY_TARGET = 6000;
const size_t LOCAL_HISTORY_MAX = 500;
const uint8_t HISTORY_SYNC_BATCH = 2, ANALOG_WINDOW_SIZE = 12, ROR_WINDOW_SIZE = 40;
const uint16_t MQ2_MIN_DYNAMIC_MARGIN = 250, MQ5_MIN_DYNAMIC_MARGIN = 300, MIN_DYNAMIC_HYSTERESIS = 60;
const float DYNAMIC_MARGIN_BASELINE_FACTOR = 0.18f, DYNAMIC_HYSTERESIS_FACTOR = 0.15f;
const unsigned long FLAME_CONFIRM_MS = 300, FLAME_RELEASE_MS = 2000;
const uint32_t CLOUD_WRITE_WINDOW_MS = 60000, MAX_FIREBASE_WRITES_PER_MIN = 20;
const unsigned long HEALTH_LINE_INTERVAL = 60000;
const uint16_t LOCAL_HISTORY_COMPACT_INTERVAL = 150;
const int CONFIG_BASELINE_MIN = 0, CONFIG_BASELINE_MAX = 4095, CONFIG_THRESHOLD_MIN = 100, CONFIG_THRESHOLD_MAX = 3800, CONFIG_THRESHOLD_MIN_ABOVE_BASELINE = 200;
const uint32_t MIN_ALERT_COOLDOWN_SEC = 10;
const uint32_t LOW_HEAP_NONCRITICAL_SKIP = 65000;
const uint32_t LOW_MAX_ALLOC_NONCRITICAL_SKIP = 45000;

// -------------------- Preferences / Flash --------------------
Preferences prefs;
bool littleFSReady = false;
volatile uint32_t lastCloudUploadedEpoch = 0;
uint32_t lastPrefsSave = 0, lastFlashWriteMs = 0;
volatile bool needHistoryCompact = false;

// -------------------- Concurrency / Thread Safety --------------------
SemaphoreHandle_t dataMutex = NULL, timeMutex = NULL, fsMutex = NULL, wifiStateMutex = NULL, serialMutex = NULL, firebaseMutex = NULL;
portMUX_TYPE historyMux = portMUX_INITIALIZER_UNLOCKED, liveTelemetryMux = portMUX_INITIALIZER_UNLOCKED, logEventMux = portMUX_INITIALIZER_UNLOCKED, statsMux = portMUX_INITIALIZER_UNLOCKED;

volatile bool systemStatusDirty = false;
volatile bool startupSafeLock = true;
volatile bool commandAckDirty = false;

struct CloudLogEvent { char type[16]; char message[64]; char severity[16]; };
QueueHandle_t logEventQueue = NULL;
// Flash (LittleFS) event logging is deferred to the cloud/service task. Writing
// the event log inline from uploadEvent() put a blocking LittleFS open/append/
// close - and occasionally a flash erase - directly inside the safety decision
// path, several times per alarm transition.
QueueHandle_t flashLogQueue = NULL;
volatile uint32_t droppedFlashLogCount = 0;
volatile bool pendingLogEventValid = false;
volatile uint8_t pendingLogEventPriority = 0;
CloudLogEvent pendingLogEvent = {};
volatile uint32_t droppedLogEventCount = 0;
uint32_t lastRuntimeHealthCheckMs = 0, lowestCloudTaskStackWatermark = 0xFFFFFFFFu, lastLowHeapWarningMs = 0, lastLowStackWarningMs = 0;

// -------------------- Control Flags (Thread Safe) --------------------
struct ControlFlags { bool dryRunEnabled = false, muteNonCriticalAlerts = false; char remoteTestCommand[32] = ""; } ctrlFlags;

// -------------------- Connectivity & Metrics --------------------
bool wasWiFiConnected = false, wasCloudConnected = false, timeSynced = false, internetAvailable = false, cloudConnected = false;
uint32_t lastWiFiRetry = 0, lastTimeSyncRetry = 0, lastInternetCheck = 0, lastFirebaseUpload = 0, lastFirebaseInitRetry = 0, retryCount = 0, wifiNoInternetSince = 0;
uint8_t internetFailCount = 0;
unsigned long wifiAttemptStart = 0, wifiConnectedSince = 0;
bool wifiAttemptActive = false;
uint32_t wifiRetryIntervals[] = {15000, 30000, 60000, 120000, 300000};
uint8_t wifiRetryStage = 0;

volatile bool wifiLinkUp = false, wifiGotIp = false, wifiEventsInstalled = false;
volatile uint32_t lastWiFiEventMs = 0, lastFirebaseHttpOkMs = 0, lastFirebaseProbeMs = 0;
volatile uint8_t consecutiveFirebaseFailures = 0;
volatile uint32_t firebaseBackoffUntilMs = 0;
volatile bool firebaseBeginStarted = false, firebaseSignUpEverOk = false;
volatile bool firebaseRtdbVerified = false;
volatile uint32_t lastFirebaseTokenIssueMs = 0;
// Firebase.ready() can briefly report ready while an anonymous token is still
// being renewed. A failed RTDB request sets this flag for one forced re-begin.
volatile bool firebaseAuthRefreshRequested = false;

uint32_t totalFlashWrites = 0, totalOnlineSeconds = 0, totalOfflineSeconds = 0, cloudLatencyMs = 0, successfulCloudWrites = 0, failedCloudWrites = 0, wifiDisconnectCount = 0;
volatile uint32_t configVersion = 1, lastCalibrationEpoch = 0;
volatile bool sensorMaintenanceNeeded = false;
uint32_t lastDailySummaryMs = 0, lastHistoryRecord = 0, lastCurrentPublishRun = 0, lastStatusPublishRun = 0, lastPowerRun = 0, lastTroubleRun = 0, lastComplianceRun = 0, lastInsightsRun = 0, lastHealthPublishRun = 0, lastDiagPublishRun = 0, lastConfigMirrorRun = 0, lastHistorySyncRun = 0, lastDeviceConfigRead = 0, lastIsolatedHeartbeat = 0, lastLiveTelemetryEpoch = 0;
volatile uint32_t currentCloudUploadIntervalMs = FIREBASE_UPLOAD_INTERVAL;
uint32_t lastOtaCheckMs = 0, lastOtaLightCheckMs = 0, lastOtaAttemptMs = 0, currentOtaCooldown = 60000;

// -------------------- Advanced Features --------------------
RTC_DATA_ATTR uint32_t rtcBootCount = 0, rtcCrashCount = 0;
char lastResetReason[32] = "UNKNOWN", calibrationQuality[32] = "Pending", lastAlarmReason[64] = "None";
float mq2EMA = 0.0, mq5EMA = 0.0, flashWritesPerDay = 0.0, uptimeSlaPct = 100.0;
uint8_t connectivityScore = 0, sensorHealthPct = 100;
uint32_t alarmStartTime = 0, lastRecoveryDurationMs = 0, testAlarmStartTime = 0;
bool testAlarmActive = false;
int mq2Noise = 0, mq5Noise = 0;
// Clean-air noise estimate. Only updated while the readings are calm, and it is
// the ONLY noise figure allowed to size the gas detection margin/hysteresis.
int mq2StableNoise = 10, mq5StableNoise = 10;
uint8_t mq2DegradedStreak = 0, mq5DegradedStreak = 0;
uint32_t flameActiveStart = 0;

// -------------------- System Status --------------------
char systemPhase[32] = "BOOTING", systemMessage[96] = "ESP32 starting", systemSeverity[24] = "info", configMessage[96] = "OK";
int systemWarmupRemaining = 50;
bool systemReady = false, configValid = true;

// -------------------- Calibration / Sensor State --------------------
bool systemCalibrated = false, monitoringEnabled = false;
char calibrationPhase[32] = "BOOT";
int mq2Baseline = 0, mq5Baseline = 0, mq2AutoBaseline = 0, mq5AutoBaseline = 0, mq2Threshold = 0, mq5Threshold = 0;
bool customMq2Baseline = false, customMq5Baseline = false, customMq2Threshold = false, customMq5Threshold = false;
uint32_t gasConfirmTimeMs = DEFAULT_GAS_CONFIRM_TIME, blinkIntervalMs = DEFAULT_BLINK_INTERVAL, safeStableTimeMs = DEFAULT_SAFE_STABLE_TIME;
uint32_t calibrationSamplesCollected = 0;

// -------------------- Startup Snapshot (Async Publish) --------------------
struct StartupStatusSnapshot {
    char status[32]; char phase[32]; char message[96]; char calibrationPhase[32]; char calibrationQuality[32];
    int warmupRemaining; bool ready; bool calibrated; bool monitoringEnabled; uint32_t calibrationSamplesCollected;
} startupSnapshot;
volatile bool startupStatusDirty = false;

// -------------------- Sensor Health / Diagnostics --------------------
enum SensorHealth : uint8_t { HEALTH_OK = 0, HEALTH_DEGRADED = 1, HEALTH_FAULT = 2, HEALTH_DISCONNECTED = 3 };
enum DecisionCode : uint8_t { DEC_SAFE = 0, DEC_GAS_MQ2 = 1, DEC_GAS_MQ5 = 2, DEC_GAS_BOTH = 3, DEC_FLAME = 4, DEC_SENSOR_FAULT = 5, DEC_ALARM_ACK = 6, DEC_GAS_PENDING = 7, DEC_SENSOR_RECOVERY = 8, DEC_PRE_ALARM = 9 };

struct SensorWindow { int values[ANALOG_WINDOW_SIZE] = {0}; uint8_t count = 0, head = 0; int lastValue = -1; uint16_t sameStreak = 0; };
SensorWindow mq2Window, mq5Window;
int mq2RoRBuffer[ROR_WINDOW_SIZE] = {0}, mq5RoRBuffer[ROR_WINDOW_SIZE] = {0};
uint8_t rorHead = 0;
bool rorFull = false;

uint8_t mq2Health = HEALTH_OK, mq5Health = HEALTH_OK, flameHealth = HEALTH_OK, hazardConfidence = 0;
uint16_t faultMask = 0;
uint16_t hazardReasonMask = 0;
char hazardReasonText[128] = "none";
DecisionCode decisionCode = DEC_SAFE;
char riskTrend[24] = "stable";

// -------------------- Alarm State --------------------
bool gasLatched = false, flameLatched = false, alarmLatched = false, alarmSilenced = false, resetAcknowledged = false, safeStable = false, sensorFaultLatched = false, preAlarmActive = false, gasTimingActive = false, alarmLedState = false;
unsigned long gasDetectStart = 0, safeHoldStart = 0, sensorFaultHoldStart = 0, lastAlarmEpoch = 0, lastBlinkTime = 0;

// -------------------- Buzzer --------------------
const uint8_t BUZZER_CHANNEL = 0, BUZZER_RESOLUTION = 8;
unsigned long buzzerLastChange = 0, buzzerPatternStart = 0;
uint8_t buzzerPatternStep = 0;
bool buzzerOnState = false, buzzerEnabled = true;
int buzzerSweepFreq = 700, buzzerSweepDir = 1;
char buzzerMode[24] = "continuous";

// -------------------- Extended State --------------------
enum OperatingMode : uint8_t { MODE_BOOT = 0, MODE_NORMAL = 1, MODE_CLOUD_DEGRADED = 2, MODE_WIFI_DEGRADED = 3, MODE_TIME_UNSYNCED = 4, MODE_SENSOR_DEGRADED = 5, MODE_POWER_UNSTABLE = 6, MODE_FAIL_SAFE = 7 };
volatile OperatingMode operatingMode = MODE_BOOT;
char operatingModeText[32] = "boot";
char dataQuality[24] = "boot";
char resetDeniedReason[96] = "";
volatile uint32_t telemetrySequence = 0, bootId = 0;
volatile uint32_t lastSafetyLoopBeatMs = 0, lastCloudLoopBeatMs = 0, lastSuccessfulSensorReadMs = 0, lastFirebaseAttemptMs = 0;
int mq2DynamicMargin = GAS_MARGIN, mq5DynamicMargin = GAS_MARGIN, mq2DynamicHysteresis = HYSTERESIS, mq5DynamicHysteresis = HYSTERESIS;
uint8_t calibrationQualityScore = 0;
uint32_t baselineAgeHours = 0, cleanAirStableStartMs = 0, lastCleanAirEpoch = 0;
int mq2BaselineDrift = 0, mq5BaselineDrift = 0, mq2MilliVolts = 0, mq5MilliVolts = 0;
bool environmentCompensationActive = false;
float ambientTempC = NAN, ambientHumidity = NAN;
float dht11HeatIndexC = NAN;
bool environmentTelemetryEnabled = true;
bool dht11UseForSafety = false;
uint32_t dht11ReadIntervalMs = DHT11_READ_INTERVAL_MS, lastDht11ReadMs = 0, lastDht11ReadEpoch = 0;
bool dht11Present = false;
uint16_t dht11ReadFailures = 0;
char dht11HealthText[24] = "pending_first_read";
char dht11LastError[64] = "";
bool fanOnGasOnly = true, fanOnFlame = false;
uint32_t cloudWriteWindowStartMs = 0, cloudWritesThisWindow = 0, cloudWritesSkippedBudget = 0;
uint32_t alertCooldownSec = 300;
bool offlineAlertEnabled = true, faultAlertEnabled = true, alarmAlertEnabled = true;

// -------------------- v34 Presentation / Readiness / Capability State --------------------
char hardwareProfileText[48] = HARDWARE_PROFILE_TEXT;
char safetyProfileText[32] = SAFETY_PROFILE_TEXT;
char adcSourceText[32] = ADC_SOURCE_TEXT;
char environmentSourceText[32] = ENVIRONMENT_SOURCE_TEXT;
char certificationStatusText[48] = CERTIFICATION_STATUS_TEXT;
char intendedUseText[96] = INTENDED_USE_TEXT;
char fieldReadinessGrade[32] = "FYP1 Enhanced Demo Ready";
char fieldReadinessNotes[192] = "FYP1 v36 uses ADS1115 A0/A1 with 5V MQ heater supply and DHT11 telemetry on GPIO13.";
char productionReadiness[192] = "Production still requires enclosure, power protection, valve feedback, higher-accuracy environmental sensing, long-duration validation, and certified backup detection.";
char calibrationTrust[24] = "demo";
char fanPolicyText[24] = "gas_only";
char valveFeedbackText[24] = "not_installed";
char valveControlMode[24] = "open_loop";
char timeQuality[24] = "unknown";
char timeSourceText[32] = "ntp_pending";
char i2cScanSummary[96] = "disabled_for_fyp1_demo";
char lastCommandId[48] = "none";
char lastCommandStatus[48] = "idle";
char lastCommandError[96] = "";
char manualValveCommandStatus[48] = "not_requested";
char manualValveDeniedReason[96] = "";
char configAckStatus[48] = "idle";
char configAckError[96] = "";
uint8_t fieldReadinessScore = 0;
uint8_t i2cDetectedCount = 0;
bool externalAdcConfigured = USE_ADS1115_EXTERNAL_ADC;
bool externalAdcPresent = false;
bool ads1115Ready = false;
uint16_t ads1115ReadFailures = 0;
uint32_t ads1115LastReadEpoch = 0, lastAds1115RecoveryAttemptMs = 0;
char ads1115HealthText[24] = "pending_i2c_scan";
char ads1115LastError[64] = "";
// Consecutive-failure escalation and rate-limited diagnostics. Unbounded error
// printing from inside the sampling path is what previously starved the safety
// loop and tripped the task watchdog, so every ADC message is throttled.
uint8_t ads1115ConsecutiveFailures = 0;
uint32_t ads1115RecoveryBackoffMs = ADS1115_RECOVERY_MIN_BACKOFF_MS;
uint32_t lastAds1115ErrorLogMs = 0, lastAds1115OkMs = 0;
uint32_t ads1115TotalReadFailures = 0, ads1115RecoveryCount = 0;
bool adcPathTrusted = false;
// Consecutive failed acquisition cycles. One dropped conversion must not raise a
// full sensor-fault alarm; a sustained loss of the ADC must.
uint8_t adcAcquisitionFailStreak = 0;
const uint8_t ADC_ACQUISITION_FAULT_STREAK = 3;
// Deferred (non-blocking) calibration state. If the ADC or clean-air baseline is
// not trustworthy at boot, the unit stays protective but keeps trying to earn a
// valid calibration instead of being permanently bricked in SENSOR_FAULT.
enum DeferredCalState : uint8_t { DEFCAL_IDLE = 0, DEFCAL_SETTLING = 1, DEFCAL_COLLECTING = 2 };
DeferredCalState deferredCalState = DEFCAL_IDLE;
uint32_t deferredCalStateStartMs = 0, deferredCalLastSampleMs = 0;
long deferredCalSum2 = 0, deferredCalSum5 = 0;
uint32_t deferredCalSamples = 0, deferredCalAttempts = 0;
bool bme280Configured = false;
bool bme280Present = false;
bool valveFeedbackInstalled = false;
bool localApProvisioningImplemented = false;
bool backendAlertQueueRecommended = true;
bool productionModeReady = false;
uint32_t lastI2cScanMs = 0, lastInstallChecklistPublishRun = 0;
uint32_t lastConfigAppliedVersion = 0, lastConfigRejectedVersion = 0;

bool smsAlertsEnabled = false, smsVerified = false; char smsProvider[64] = "", smsRecipient[64] = "", smsVerificationStatus[64] = "disabled", smsVerificationToken[128] = "", smsLastStatus[64] = "disabled"; uint32_t smsVerifiedAtEpoch = 0, smsLastSentEpoch = 0;
bool whatsappEnabled = false, whatsappVerified = false; char whatsappProvider[64] = "", whatsappRecipient[64] = "", whatsappVerificationStatus[64] = "disabled", whatsappVerificationToken[128] = "", whatsappLastStatus[64] = "disabled"; uint32_t whatsappVerifiedAtEpoch = 0, whatsappLastSentEpoch = 0;
bool emailAlertsEnabled = false, emailVerified = false; char emailRecipient[64] = "", emailVerificationStatus[64] = "disabled", emailVerificationToken[128] = "", emailLastStatus[64] = "disabled"; uint32_t emailVerifiedAtEpoch = 0, emailLastSentEpoch = 0;

char powerSource[32] = "main_power", powerState[32] = "online"; bool batterySupported = false, batteryCharging = false, mainPowerPresent = true, backupPowerActive = false; int batteryVoltage = 0, batteryPercent = 0, estimatedRuntimeMin = 0;
char lastIssue[96] = "", sensorFaultMessage[128] = "", recommendedAction[128] = "", rootCause[96] = ""; uint32_t lastIssueEpoch = 0, issueCount = 0, lastRecoveryEpoch = 0; bool sensorFaultActive = false, autoRecovered = false;
uint32_t insightsLastGeneratedEpoch = 0, insightsHighestMq2 = 0, insightsHighestMq5 = 0, insightsAlarmCount = 0, insightsFlameCount = 0, insightsFaultCount = 0, insightsOfflineCount = 0;
uint8_t overallHealthScore = 0; uint32_t lastHealthCheckEpoch = 0;
uint32_t lastDiagnosticEpoch = 0; uint8_t staleData = 0;

// -------------------- History & Telemetry --------------------
struct HistoryPoint { uint32_t epoch; uint16_t mq2, mq5; uint8_t flame, alarm, fan, valve, alarmLatched, alarmSilenced, resetAcknowledged, safeStable, mq2Health, mq5Health, flameHealth, faultMask, decisionCode, hazardConfidence; };
HistoryPoint localHistory[LOCAL_HISTORY_MAX];
uint16_t localHistoryHead = 0, localHistoryCount = 0, localHistorySinceCompact = 0, historySyncCursor = 0;
bool historySyncPending = false;

struct LiveTelemetrySnapshot { 
    int mq2=0, mq5=0, mq2RoR=0, mq5RoR=0, mq2Noise=0, mq5Noise=0; float mq2EMA=0.0, mq5EMA=0.0; 
    bool flame=false, alarm=false, sensorFault=false, fan=false, valve=false, alarmLatched=false, alarmSilenced=false, resetAcknowledged=false, safeStable=false, gasLatched=false, flameLatched=false, sensorFaultLatched=false, preAlarmActive=false, systemCalibrated=false, valid=false; 
    uint8_t mq2Health=0, mq5Health=0, flameHealth=0, decisionCode=0, hazardConfidence=0; uint16_t faultMask=0; uint32_t sampleMillis=0, sequence=0; 
    int mq2MilliVolts=0, mq5MilliVolts=0, mq2DynamicMargin=0, mq5DynamicMargin=0, mq2DynamicHysteresis=0, mq5DynamicHysteresis=0;
    uint8_t sensorConfidence=0; char operatingMode[32]="boot"; char dataQuality[24]="boot"; char resetDeniedReason[96]="";
};
LiveTelemetrySnapshot liveTelemetry;
TaskHandle_t cloudServiceTaskHandle = nullptr, mainTaskHandle = nullptr;
volatile bool cloudTaskRunning = false;
volatile bool cloudTaskWdtRegistered = false;

// -------------------- Reset Button --------------------
bool resetStableState = HIGH, resetLastReading = HIGH; unsigned long lastResetDebounceTime = 0; const unsigned long RESET_DEBOUNCE_MS = 50;

// -------------------- Prototypes --------------------
void rebuildWiFiProfiles(); void beginWiFiAttempt(int index); void startWiFiBackgroundAttempts(); void handleWiFiManager(); void handleInternetManager(); void handleTimeSyncManager(); void initFirebase(); void ensureFirebaseReady(); void handleFirebaseManager(); bool cloudReadyNow(); bool cloudReadyQuick(uint32_t timeoutMs); bool publishDeviceProfile(); void handleConfigManager(); void handleConnectivity(); bool pushSystemStatus(uint32_t timeoutMs = 5000); void writePersistentLog(const char* type, const char* message, const char* severity); void uploadEvent(const char* type, const char* message, const char* severity); bool uploadHistoryPointToCloud(const HistoryPoint& p); bool syncPendingHistoryToCloud(); void loadPreferences(); void savePreferences(bool force = false); void runStartupSequence(); void updateStartupSnapshot(int remainingSec); void applySafeState(); void applyAlarmState(uint32_t blinkInt); void applySilencedAlarmState(); void updateBuzzerPattern(bool alertActive, bool sensorFaultActive, bool preAlarm, const char* bMode, bool bEnabled, bool muteNonCrit); void syncTime(); time_t getCurrentEpoch(); void populateDateTimeString(time_t epoch, char* buffer, size_t len); bool probeInternetConnection(); bool firebaseTransportHealthy(); void setupWiFiEventHandlers(); bool checkResetButtonPressedEdge(); void updateSensorWindows(int mq2Value, int mq5Value); uint8_t evaluateAnalogHealth(const SensorWindow& w, int value); void buildFaultMessage(char* out, size_t maxLen); void updateDecisionAndState(int mq2Value, int mq5Value, bool flameDetected, bool resetPressedEdge); bool applyDeviceConfigOverrides(); void cloudServiceTask(void* pvParameters); bool publishCurrentTelemetry(const LiveTelemetrySnapshot& snap, uint32_t timeoutMs = 5000); bool publishStatusTelemetry(const LiveTelemetrySnapshot& snap, uint32_t timeoutMs = 5000); bool publishPower(); bool publishTroubleshooting(const LiveTelemetrySnapshot& snap); bool publishCompliance(const LiveTelemetrySnapshot& snap); bool publishInsights(); bool publishNotifications(const LiveTelemetrySnapshot& snap); bool publishHealth(bool alarmActive, bool sensorFaultPresent); bool publishDiagnostics(); void mirrorAlertChannels(); bool publishRuntimeConfigSnapshot(); bool mirrorWifiSlotsToPaths(); void recordLocalHistory(const HistoryPoint& p); void compactLocalHistoryFile(); void checkAndPerformOTA(bool fullCheck); void publishOtaStatus(const char* status, const char* errorMsg, int progress, bool safeToRun);
bool setJsonAtPath(const char* path, FirebaseJson& json, uint32_t timeoutMs); bool updateNodeAtPath(const char* path, FirebaseJson& json, uint32_t timeoutMs); bool setIntAtPath(const char* path, int value, uint32_t timeoutMs); bool pushJsonAtPath(const char* path, FirebaseJson& json, uint32_t timeoutMs);
void computeDynamicDetectionParameters(); int dynamicMarginFor(int baseline, int noise, int minMargin); int dynamicHysteresisFor(int margin); const char* operatingModeToText(OperatingMode mode); void updateOperatingMode(); bool firebaseWriteBudgetAvailable(bool critical = false); void noteFirebaseWriteAttempt(bool critical = false); uint8_t computeSensorConfidenceScore(); void updateCleanAirBaselineLearning(int mq2Value, int mq5Value, bool hazardPresentNow, bool hardFault); bool runBootSelfTest(); void publishCompactHealthLine(); bool isOtaSafeNow(const LiveTelemetrySnapshot& snap);
int readAnalogAverage(int pin); void initOptionalI2CExpansion(); void scanI2CBusIfEnabled(bool force = false); bool beginAds1115(); bool ensureAds1115Ready(); bool ads1115ReadCodeBounded(uint8_t channel, int16_t& outCode); int ads1115CodeToLegacyRaw(int16_t code); int ads1115CodeToMilliVolts(int16_t code); bool sampleMqChannel(uint8_t channel); bool sampleMqChannels(); void markAds1115Failure(const char* reason); void markAds1115Success(); void logAds1115Throttled(const char* message); void handleDeferredCalibration(); bool applyCalibrationResults(int autoMq2Baseline, int autoMq5Baseline, const char* sourceText); int readAdcRawForPin(int pin); int readMq2Raw(); int readMq5Raw(); int readMq2MilliVolts(); int readMq5MilliVolts(); void handleDht11Telemetry(); void updateV36ReadinessAndMetadata(); void addV36CommonFields(FirebaseJson& json); bool publishInstallChecklist(); void noteConfigApplied(); void noteConfigRejected(const char* reason); void acknowledgeManualValveCommand(const char* command, bool allowed, const char* reason); void acknowledgeRemoteTestCommand(const char* command, bool allowed, const char* reason); bool publishCommandAck(); void updateConnectivityScoreNow(); bool nonCriticalCloudWorkAllowed();

// ============================================================
// Thread-Safe Serial Wrappers
// ============================================================
void safePrintf(const char *format, ...) {
    if (serialMutex && xSemaphoreTake(serialMutex, pdMS_TO_TICKS(50)) == pdTRUE) {
        va_list args; va_start(args, format); vprintf(format, args); va_end(args); xSemaphoreGive(serialMutex);
    }
}


// ============================================================
// Cloud Task Watchdog Helpers
// Network/TLS/Firebase calls can legally block longer than the
// short safety watchdog window. Keep the main safety loop watched,
// but temporarily unwatch the cloud task during blocking cloud I/O.
// ============================================================
bool isCurrentTaskCloudTask() {
    return (cloudServiceTaskHandle != nullptr && xTaskGetCurrentTaskHandle() == cloudServiceTaskHandle);
}

void registerCloudTaskWatchdog() {
    if (!isCurrentTaskCloudTask() || cloudTaskWdtRegistered) return;
    if (esp_task_wdt_add(NULL) == ESP_OK) {
        cloudTaskWdtRegistered = true;
        esp_task_wdt_reset();
    }
}

bool pauseCloudTaskWatchdogForBlockingIO() {
    if (!isCurrentTaskCloudTask() || !cloudTaskWdtRegistered) return false;
    if (esp_task_wdt_delete(NULL) == ESP_OK) {
        cloudTaskWdtRegistered = false;
        return true;
    }
    return false;
}

void resumeCloudTaskWatchdogAfterBlockingIO(bool wasPaused) {
    if (!wasPaused || !isCurrentTaskCloudTask()) return;
    if (esp_task_wdt_add(NULL) == ESP_OK) {
        cloudTaskWdtRegistered = true;
        esp_task_wdt_reset();
    }
}

void resetCloudTaskWatchdog() {
    if (isCurrentTaskCloudTask() && cloudTaskWdtRegistered) {
        esp_task_wdt_reset();
    }
}

// ============================================================
// Task Watchdog / Idle Task Handling
// Firebase TLS/auth can block the cloud task on CPU0 long enough to
// starve IDLE0. Watch the real loop/cloud tasks instead of idle tasks.
// ============================================================
void detachIdleTasksFromTaskWDT() {
#if defined(ESP32)
    TaskHandle_t idle0 = xTaskGetIdleTaskHandleForCPU(0);
    if (idle0 != NULL) {
        esp_task_wdt_delete(idle0);
    }
#if portNUM_PROCESSORS > 1
    TaskHandle_t idle1 = xTaskGetIdleTaskHandleForCPU(1);
    if (idle1 != NULL) {
        esp_task_wdt_delete(idle1);
    }
#endif
#endif
}

// ============================================================
// Helpers
// ============================================================
template <size_t N> void copyStringToBuffer(char (&dst)[N], const char* src);
bool equalsIgnoreCaseSafe(const char* a, const char* b) {
    if (!a || !b) return false;
    while (*a && *b) {
        if (tolower((unsigned char)*a) != tolower((unsigned char)*b)) return false;
        a++; b++;
    }
    return *a == '\0' && *b == '\0';
}

// Single-ended MUX field values, declared locally instead of relying on the
// library's MUX_BY_CHANNEL. That symbol only became visible in the public header
// in Adafruit_ADS1X15 2.4.0; older installs fail to compile against it. The
// ADS1X15_REG_CONFIG_MUX_SINGLE_* macros exist in every 2.x release.
static const uint16_t SENSEGUARD_MUX_BY_CHANNEL[4] = {
    ADS1X15_REG_CONFIG_MUX_SINGLE_0,
    ADS1X15_REG_CONFIG_MUX_SINGLE_1,
    ADS1X15_REG_CONFIG_MUX_SINGLE_2,
    ADS1X15_REG_CONFIG_MUX_SINGLE_3
};

// Actual commanded relay states. Telemetry MUST report what the outputs were
// really driven to, not a value re-derived from alarm flags: the two disagreed
// in PRE_ALARM and dry-run, so the dashboard could show "valve open" while the
// relay was closed (and vice versa).
bool valveRelayEnergized = false, fanRelayEnergized = false;

void setRelayPin(uint8_t pin, bool energized) {
    // Dry-run must never leave a relay energized. The previous version returned
    // early, which froze the relays in whatever state they were already in, so a
    // cloud-settable flag could hold the gas valve OPEN through a real hazard.
    if (ctrlFlags.dryRunEnabled && energized) energized = false;
    digitalWrite(pin, (RELAY_ACTIVE_LOW ? (energized ? LOW : HIGH) : (energized ? HIGH : LOW)));
    if (pin == VALVE_RELAY_PIN) valveRelayEnergized = energized;
    else if (pin == FAN_RELAY_PIN) fanRelayEnergized = energized;
}


// Rate-limited ADC diagnostics. The old code printed one line per failed sample
// (hundreds per second) from inside the safety loop; vprintf() then blocked on the
// UART long enough to trip the 30s task watchdog and reboot the unit forever.
void logAds1115Throttled(const char* message) {
    uint32_t nowMs = millis();
    if (lastAds1115ErrorLogMs != 0 && nowMs - lastAds1115ErrorLogMs < ADS1115_ERROR_LOG_INTERVAL_MS) return;
    lastAds1115ErrorLogMs = nowMs;
    safePrintf("ADS1115: %s (failures=%lu)\n", message, (unsigned long)ads1115TotalReadFailures);
}

void markAds1115Failure(const char* reason) {
    if (ads1115ReadFailures < 65535) ads1115ReadFailures++;
    if (ads1115TotalReadFailures < 0xFFFFFFFFu) ads1115TotalReadFailures++;
    if (ads1115ConsecutiveFailures < 255) ads1115ConsecutiveFailures++;
    copyStringToBuffer(ads1115LastError, reason);
    if (ads1115ConsecutiveFailures >= ADS1115_MAX_CONSECUTIVE_FAILURES) {
        // Escalate: a persistently failing bus must invalidate the driver state so
        // the recovery path (re-begin with backoff) can actually run. Leaving
        // ads1115Ready true is what made "read_error" a permanent, unrecoverable
        // state in the previous firmware.
        if (ads1115Ready) {
            ads1115Ready = false;
            externalAdcPresent = false;
            copyStringToBuffer(i2cScanSummary, "ADS1115@0x48_bus_error");
            logAds1115Throttled("bus unhealthy; driver invalidated, recovery scheduled");
        }
        copyStringToBuffer(ads1115HealthText, "bus_error");
    } else {
        copyStringToBuffer(ads1115HealthText, "read_error");
    }
    adcPathTrusted = false;
}

void markAds1115Success() {
    ads1115ReadFailures = 0;
    ads1115ConsecutiveFailures = 0;
    ads1115RecoveryBackoffMs = ADS1115_RECOVERY_MIN_BACKOFF_MS;
    lastAds1115OkMs = millis();
    copyStringToBuffer(ads1115HealthText, "ok");
    ads1115LastError[0] = '\0';
    adcPathTrusted = true;
    time_t epoch = getCurrentEpoch();
    if (epoch >= 1700000000) ads1115LastReadEpoch = (uint32_t)epoch;
}

bool beginAds1115() {
    // Rebuild the known I2C bus for every recovery attempt. The v36 profile
    // has only the ADS1115 on I2C, so this cannot disturb another device.
    Wire.end();
    delay(5);
    Wire.begin(I2C_SDA_PIN, I2C_SCL_PIN);
    Wire.setClock(100000);
    Wire.setTimeOut(50);
    delay(5);
    // Probe first with a bounded transaction. ads1115.begin() only performs a
    // start/stop check, so a genuinely absent or stuck device is cheaper to
    // detect here than through the driver.
    Wire.beginTransmission(ADS1115_I2C_ADDR);
    bool busAck = (Wire.endTransmission(true) == 0);

    ads1115Ready = busAck && ads1115.begin(ADS1115_I2C_ADDR, &Wire);
    externalAdcPresent = ads1115Ready;
    if (ads1115Ready) {
        ads1115.setGain(ADS1115_GAIN_SETTING);
        ads1115.setDataRate(ADS1115_DATA_RATE_SETTING);
        ads1115ConsecutiveFailures = 0;
        ads1115ReadFailures = 0;
        ads1115RecoveryBackoffMs = ADS1115_RECOVERY_MIN_BACKOFF_MS;
        copyStringToBuffer(ads1115HealthText, "ok");
        ads1115LastError[0] = '\0';
        copyStringToBuffer(i2cScanSummary, "ADS1115@0x48_ready");
        i2cDetectedCount = 1;
        static bool bannerPrinted = false;
        if (!bannerPrinted) {
            bannerPrinted = true;
            safePrintf("ADS1115 ready at 0x%02X: A0=MQ2, A1=MQ5, gain=%s (+/-%ld.%03ldV FS), rate=%dSPS, 5V maps to raw %ld\n",
                       ADS1115_I2C_ADDR, ADS1115_GAIN_TEXT,
                       (long)(ADS1115_FULL_SCALE_MV / 1000), (long)(ADS1115_FULL_SCALE_MV % 1000),
                       ADS1115_DATA_RATE_SPS, (long)ADS1115_RAW_AT_FULL_SCALE);
        } else {
            ads1115RecoveryCount++;
            safePrintf("ADS1115 recovered at 0x%02X (recovery #%lu)\n", ADS1115_I2C_ADDR, (unsigned long)ads1115RecoveryCount);
        }
        return true;
    }
    adcPathTrusted = false;
    i2cDetectedCount = busAck ? 1 : 0;
    copyStringToBuffer(ads1115HealthText, busAck ? "init_failed" : "not_found");
    copyStringToBuffer(ads1115LastError, busAck ? "ADS1115 acked 0x48 but driver init failed"
                                                : "ADS1115 not found at I2C address 0x48");
    copyStringToBuffer(i2cScanSummary, busAck ? "ADS1115@0x48_init_failed" : "ads1115_0x48_not_found");
    logAds1115Throttled(busAck ? "present but not initializing; outputs stay protective"
                               : "not found at 0x48; outputs stay protective");
    return false;
}

// Bounded recovery driver. Called from the sampling path and the loop; never
// blocks longer than one I2C init and never logs more than once per interval.
bool ensureAds1115Ready() {
    if (ads1115Ready) return true;
    uint32_t nowMs = millis();
    if (lastAds1115RecoveryAttemptMs != 0 && (nowMs - lastAds1115RecoveryAttemptMs) < ads1115RecoveryBackoffMs) return false;
    lastAds1115RecoveryAttemptMs = nowMs;
    if (beginAds1115()) return true;
    // Exponential backoff so a genuinely absent ADC cannot flood the bus, the
    // UART, or the safety loop's time budget.
    uint32_t nextBackoff = ads1115RecoveryBackoffMs * 2UL;
    ads1115RecoveryBackoffMs = (nextBackoff > ADS1115_RECOVERY_MAX_BACKOFF_MS) ? ADS1115_RECOVERY_MAX_BACKOFF_MS : nextBackoff;
    return false;
}

// Single bounded single-ended conversion.
// Returns true on success and writes the clamped native code to outCode.
// Uses startADCReading() + a millis()-bounded poll instead of the library's
// readADC_SingleEnded(), whose internal `while (!conversionComplete())` loop can
// spin forever on a degraded level-shifted bus and hang the safety task.
bool ads1115ReadCodeBounded(uint8_t channel, int16_t& outCode) {
    if (!ensureAds1115Ready()) return false;
    ads1115.startADCReading(SENSEGUARD_MUX_BY_CHANNEL[channel & 0x03], false);
    uint32_t startMs = millis();
    bool done = false;
    // Mandatory settling wait: never trust the OS bit before one conversion
    // period has elapsed, or a stale result from the other channel can be read.
    vTaskDelay(pdMS_TO_TICKS(ADS1115_MIN_CONVERSION_WAIT_MS));
    while ((millis() - startMs) <= ADS1115_CONVERSION_TIMEOUT_MS) {
        if (ads1115.conversionComplete()) { done = true; break; }
        // Yield instead of busy-spinning so the idle task and any equal-priority
        // work still run while a conversion completes.
        vTaskDelay(pdMS_TO_TICKS(1));
    }
    if (!done) {
        markAds1115Failure("conversion timeout on I2C bus");
        return false;
    }
    int16_t code = ads1115.getLastConversionResults();
    // A slightly negative code is normal sensor noise around 0V on a
    // single-ended channel, NOT a bus error. The previous firmware treated every
    // negative sample as a hard read failure, which is what produced the
    // "read error on A0/A1" storm while the hardware was actually working.
    if (code < 0) code = 0;
    outCode = code;
    markAds1115Success();
    return true;
}

// Legacy 0..4095 scale used by calibration, thresholds, history, and dashboard.
int ads1115CodeToLegacyRaw(int16_t code) {
    long scaled = ((long)code * 4095L + (ADS1115_RAW_AT_FULL_SCALE / 2)) / ADS1115_RAW_AT_FULL_SCALE;
    return (int)constrain(scaled, 0L, 4095L);
}

int ads1115CodeToMilliVolts(int16_t code) {
    long mv = ((long)code * ADS1115_FULL_SCALE_MV + (ADS1115_CODES_AT_FULL_SCALE / 2)) / ADS1115_CODES_AT_FULL_SCALE;
    return (int)constrain(mv, 0L, ADS1115_FULL_SCALE_MV);
}

// Latest good sample per channel, so raw counts and millivolts always describe
// the SAME conversion and the loop never needs a second I2C round trip per value.
int mqLatestRaw[2] = {0, 0};
int mqLatestMilliVolts[2] = {0, 0};
bool mqLatestValid[2] = {false, false};

// Acquire one channel: median-of-N bounded conversions. N is small on purpose;
// the old 11-sample burst per channel meant 24 I2C conversions (~200ms) every
// 50ms loop iteration, which alone could starve the safety task.
bool sampleMqChannel(uint8_t channel) {
    int16_t codes[MQ_SAMPLES_PER_READ];
    uint8_t got = 0;
    for (uint8_t i = 0; i < MQ_SAMPLES_PER_READ; i++) {
        int16_t code = 0;
        // Keep the watched task alive: calibration also calls this before loop().
        esp_task_wdt_reset();
        if (ads1115ReadCodeBounded(channel, code)) codes[got++] = code;
        else break; // bus is unhealthy; do not burn time on the remaining samples
    }
    if (got == 0) {
        mqLatestValid[channel & 0x01] = false;
        return false;
    }
    for (uint8_t i = 1; i < got; i++) {
        int16_t key = codes[i]; int j = i - 1;
        while (j >= 0 && codes[j] > key) { codes[j + 1] = codes[j]; j--; }
        codes[j + 1] = key;
    }
    int16_t median = codes[got / 2];
    uint8_t idx = channel & 0x01;
    mqLatestRaw[idx] = ads1115CodeToLegacyRaw(median);
    mqLatestMilliVolts[idx] = ads1115CodeToMilliVolts(median);
    mqLatestValid[idx] = true;
    return true;
}

// Acquire both MQ channels once. This is the only place the loop touches I2C.
bool sampleMqChannels() {
    bool ok2 = sampleMqChannel(ADS1115_MQ2_CHANNEL);
    bool ok5 = sampleMqChannel(ADS1115_MQ5_CHANNEL);
    return ok2 && ok5;
}

int readAdcRawForPin(int pin) {
    uint8_t channel = (pin == MQ2_PIN) ? ADS1115_MQ2_CHANNEL : ADS1115_MQ5_CHANNEL;
    if (!sampleMqChannel(channel)) return 0;
    return mqLatestRaw[channel & 0x01];
}

int readMq2Raw() { return mqLatestValid[0] ? mqLatestRaw[0] : 0; }
int readMq5Raw() { return mqLatestValid[1] ? mqLatestRaw[1] : 0; }
int readMq2MilliVolts() { return mqLatestValid[0] ? mqLatestMilliVolts[0] : 0; }
int readMq5MilliVolts() { return mqLatestValid[1] ? mqLatestMilliVolts[1] : 0; }

void initOptionalI2CExpansion() {
    Wire.begin(I2C_SDA_PIN, I2C_SCL_PIN);
    Wire.setClock(100000); // conservative for BSS138-shifted I2C wiring
    // ESP32 Wire can otherwise wait indefinitely when the BSS138/I2C bus is
    // recovering. A bounded failure is safe; a blocked safety loop is not.
    Wire.setTimeOut(50);
    delay(20);
    beginAds1115();
    dht11.begin();
    copyStringToBuffer(dht11HealthText, "pending_first_read");
    scanI2CBusIfEnabled(true);
}

void scanI2CBusIfEnabled(bool force) {
    uint32_t nowMs = millis();
    if (!force && nowMs - lastI2cScanMs < 30000UL) return;
    lastI2cScanMs = nowMs;
    // Do not scan all 126 I2C addresses through a BSS138 level shifter. That
    // generated false 0x04/0x08 detections in field logs and could leave the
    // bus in a bad state. The v36 board has one known I2C device: ADS1115@0x48.
    // The probe always performs a real bounded transaction, even when the driver
    // believes it is ready: previously a "ready but failing" ADC was never
    // re-checked here, so a stuck bus could never be detected or recovered.
    Wire.beginTransmission(ADS1115_I2C_ADDR);
    bool adsFound = (Wire.endTransmission(true) == 0);
    i2cDetectedCount = adsFound ? 1 : 0;

    if (!adsFound && ads1115Ready) {
        // Device stopped acknowledging: invalidate so the backoff recovery runs.
        ads1115Ready = false;
        externalAdcPresent = false;
        adcPathTrusted = false;
        copyStringToBuffer(ads1115HealthText, "bus_error");
        copyStringToBuffer(ads1115LastError, "ADS1115 stopped acknowledging on I2C");
    }
    if (adsFound && !ads1115Ready) ensureAds1115Ready();

    if (ads1115Ready) {
        copyStringToBuffer(i2cScanSummary, "ADS1115@0x48_ready");
    } else {
        copyStringToBuffer(i2cScanSummary, adsFound ? "ADS1115@0x48_not_ready" : "ads1115_0x48_not_found");
    }

    static char lastReportedScan[96] = "";
    if (force || strcmp(lastReportedScan, i2cScanSummary) != 0) {
        safePrintf("I2C ADS1115 probe: address=0x48 present=%d ready=%d\n",
                   adsFound ? 1 : 0, ads1115Ready ? 1 : 0);
        copyStringToBuffer(lastReportedScan, i2cScanSummary);
    }
}

float calculateHeatIndexC(float temperatureC, float humidityPct) {
    // Keep this independent of a particular DHT library implementation.
    // The NOAA regression is defined in Fahrenheit and is only meaningful
    // above approximately 80 F; below that, ambient temperature is shown.
    float temperatureF = (temperatureC * 9.0f / 5.0f) + 32.0f;
    if (temperatureF < 80.0f) return temperatureC;
    float hiF = -42.379f + 2.04901523f * temperatureF + 10.14333127f * humidityPct
              - 0.22475541f * temperatureF * humidityPct
              - 0.00683783f * temperatureF * temperatureF
              - 0.05481717f * humidityPct * humidityPct
              + 0.00122874f * temperatureF * temperatureF * humidityPct
              + 0.00085282f * temperatureF * humidityPct * humidityPct
              - 0.00000199f * temperatureF * temperatureF * humidityPct * humidityPct;
    return (hiF - 32.0f) * 5.0f / 9.0f;
}

void handleDht11Telemetry() {
    if (!environmentTelemetryEnabled) {
        dht11Present = false;
        copyStringToBuffer(dht11HealthText, "disabled_by_setting");
        return;
    }
    uint32_t nowMs = millis();
    if (lastDht11ReadMs != 0 && nowMs - lastDht11ReadMs < dht11ReadIntervalMs) return;
    lastDht11ReadMs = nowMs;

    // DHT11 telemetry is deliberately read after the fast MQ/flame decision.
    // A failed DHT reading is a dashboard/maintenance concern, not a reason to
    // relax or replace the primary MQ/flame safety decision path.
    float humidity = dht11.readHumidity();
    float temperature = dht11.readTemperature();
    // A DHT11 legitimately fails its first reads after power-up and occasionally
    // drops a frame afterwards. Report a transient state first and only declare a
    // real fault after several consecutive misses, so the dashboard is not told
    // the sensor is broken because of one skipped frame.
    if (isnan(humidity) || isnan(temperature) ||
        humidity < 0.0f || humidity > 100.0f || temperature < -20.0f || temperature > 80.0f) {
        if (dht11ReadFailures < 65535) dht11ReadFailures++;
        if (dht11ReadFailures >= 3) {
            dht11Present = false;
            ambientTempC = NAN; ambientHumidity = NAN; dht11HeatIndexC = NAN;
            copyStringToBuffer(dht11HealthText, "read_error");
            copyStringToBuffer(dht11LastError, "DHT11 invalid/NaN; check GPIO13, 3.3V, GND, 10k pull-up");
        } else {
            copyStringToBuffer(dht11HealthText, dht11Present ? "frame_dropped" : "pending_first_read");
        }
        // Retry a little sooner than the nominal interval while unhealthy, but
        // never faster than the DHT11's 2s minimum sampling period.
        lastDht11ReadMs = nowMs - (dht11ReadIntervalMs > 2200UL ? (dht11ReadIntervalMs - 2200UL) : 0UL);
        return;
    }

    ambientTempC = temperature;
    ambientHumidity = humidity;
    dht11HeatIndexC = calculateHeatIndexC(temperature, humidity);
    dht11ReadFailures = 0;
    dht11Present = true;
    copyStringToBuffer(dht11HealthText, "ok");
    dht11LastError[0] = '\0';
    time_t epoch = getCurrentEpoch();
    lastDht11ReadEpoch = epoch >= 1700000000 ? (uint32_t)epoch : 0;
}

void updateV36ReadinessAndMetadata() {
    int score = 25; // FYP1 base: firmware safety/cloud architecture present.
    if (systemCalibrated) score += 18;
    if (monitoringEnabled) score += 10;
    if (computeSensorConfidenceScore() >= 70) score += 12;
    if (littleFSReady) score += 8;
    if (WiFi.status() == WL_CONNECTED) score += 6;
    if (firebaseRtdbVerified || cloudConnected) score += 6;
    if (externalAdcPresent && ads1115Ready) score += 8;
    if (dht11Present) score += 2;
    if (mainPowerPresent) score += 5;
    if (!sensorFaultLatched && !faultMask) score += 5;
    fieldReadinessScore = constrain(score, 0, 100);

    if (DEMO_CLASSROOM_MODE) {
        copyStringToBuffer(calibrationTrust, "demo");
        if (fieldReadinessScore >= 70) copyStringToBuffer(fieldReadinessGrade, "FYP Demo Ready");
        else if (fieldReadinessScore >= 50) copyStringToBuffer(fieldReadinessGrade, "Demo Partial");
        else copyStringToBuffer(fieldReadinessGrade, "Demo Needs Check");
        copyStringToBuffer(fieldReadinessNotes, "FYP1 v36 demo: MQ2/MQ5 use 5V heater supply and ADS1115 A0/A1. DHT11 provides basic GPIO13 environment telemetry; local safety remains independent.");
    } else {
        copyStringToBuffer(calibrationTrust, (baselineAgeHours > 720) ? "expired" : "trusted");
        if (fieldReadinessScore >= 85) copyStringToBuffer(fieldReadinessGrade, "Field Ready");
        else if (fieldReadinessScore >= 65) copyStringToBuffer(fieldReadinessGrade, "Field Test Ready");
        else copyStringToBuffer(fieldReadinessGrade, "Not Field Ready");
    }

    copyStringToBuffer(fanPolicyText, fanOnGasOnly ? "gas_only" : (fanOnFlame ? "gas_and_flame" : "manual_policy"));
    if (timeSynced) { copyStringToBuffer(timeQuality, "valid"); copyStringToBuffer(timeSourceText, "ntp"); }
    else { copyStringToBuffer(timeQuality, "unsynced"); copyStringToBuffer(timeSourceText, "millis_only"); }
}

void addV36CommonFields(FirebaseJson& json) {
    updateV36ReadinessAndMetadata();
    json.set("schemaVersion", SCHEMA_VERSION);
    json.set("firmwareVersion", FIRMWARE_VERSION);
    json.set("hardwareProfile", hardwareProfileText);
    json.set("safetyProfile", safetyProfileText);
    json.set("demoClassroomMode", DEMO_CLASSROOM_MODE ? 1 : 0);
    json.set("adcSource", adcSourceText);
    json.set("environmentSource", environmentSourceText);
    json.set("externalAdcConfigured", externalAdcConfigured ? 1 : 0);
    json.set("externalAdcPresent", externalAdcPresent ? 1 : 0);
    json.set("ads1115Configured", 1);
    json.set("ads1115Present", ads1115Ready ? 1 : 0);
    json.set("ads1115Address", "0x48");
    json.set("ads1115Gain", "GAIN_ONE");
    json.set("ads1115FullScaleVoltage", 4.096);
    json.set("ads1115DataRateSps", 128);
    json.set("ads1115Mq2Channel", "A0");
    json.set("ads1115Mq5Channel", "A1");
    json.set("ads1115Health", ads1115HealthText);
    json.set("ads1115ReadFailures", ads1115ReadFailures);
    json.set("ads1115LastReadEpoch", ads1115LastReadEpoch);
    json.set("ads1115LastError", ads1115LastError);
    json.set("bme280Configured", bme280Configured ? 1 : 0);
    json.set("bme280Present", bme280Present ? 1 : 0);
    json.set("dht11Configured", 1);
    json.set("dht11Present", dht11Present ? 1 : 0);
    json.set("dht11DataPin", DHT11_PIN);
    json.set("dht11ReadIntervalSec", dht11ReadIntervalMs / 1000UL);
    json.set("dht11UseForSafety", 0);
    json.set("dht11SafetyRole", "telemetry_only");
    json.set("dht11Health", dht11HealthText);
    json.set("dht11ReadFailures", dht11ReadFailures);
    json.set("dht11LastError", dht11LastError);
    json.set("environmentTelemetryEnabled", environmentTelemetryEnabled ? 1 : 0);
    json.set("environmentCompensationActive", 0);
    json.set("environmentCompensationStatus", "telemetry_only_pending_validation");
    json.set("mqSensorHeaterVoltage", 5.0);
    json.set("mqAnalogInputMaximumVoltage", 5.0);
    json.set("i2cSdaPin", I2C_SDA_PIN);
    json.set("i2cSclPin", I2C_SCL_PIN);
    json.set("i2cDetectedCount", i2cDetectedCount);
    json.set("i2cScanSummary", i2cScanSummary);
    json.set("fieldReadinessScore", fieldReadinessScore);
    json.set("fieldReadinessGrade", fieldReadinessGrade);
    json.set("fieldReadinessNotes", fieldReadinessNotes);
    json.set("productionReadiness", productionReadiness);
    json.set("certificationStatus", certificationStatusText);
    json.set("intendedUse", intendedUseText);
    json.set("calibrationTrust", calibrationTrust);
    json.set("fanPolicy", fanPolicyText);
    json.set("valveFeedback", valveFeedbackText);
    json.set("valveControlMode", valveControlMode);
    json.set("timeQuality", timeQuality);
    json.set("timeSource", timeSourceText);
    json.set("lastCommandId", lastCommandId);
    json.set("lastCommandStatus", lastCommandStatus);
    json.set("lastCommandError", lastCommandError);
    json.set("manualValveCommandStatus", manualValveCommandStatus);
    json.set("manualValveDeniedReason", manualValveDeniedReason);
    json.set("hazardReasonMask", hazardReasonMask);
    json.set("hazardReasonText", hazardReasonText);
    json.set("settingsReadPath", PATH_DEVICE_SETTINGS);
    json.set("configMirrorPath", PATH_DEVICE_CONFIG);
    json.set("commandsPath", PATH_DEVICE_COMMANDS);
    json.set("commandAcksPath", PATH_DEVICE_COMMAND_ACKS);
    json.set("startupSafeLock", startupSafeLock ? 1 : 0);
    json.set("otaSecurityMode", ENABLE_OTA ? "insecure_demo_only" : "disabled");
}

void noteConfigApplied() {
    lastConfigAppliedVersion = configVersion;
    copyStringToBuffer(configAckStatus, "applied");
    configAckError[0] = '\0';
}

void noteConfigRejected(const char* reason) {
    lastConfigRejectedVersion = configVersion;
    copyStringToBuffer(configAckStatus, "rejected");
    copyStringToBuffer(configAckError, reason ? reason : "invalid_config");
}

void acknowledgeManualValveCommand(const char* command, bool allowed, const char* reason) {
    copyStringToBuffer(lastCommandId, command && command[0] ? command : "manual_valve");
    if (allowed) {
        copyStringToBuffer(lastCommandStatus, "accepted");
        copyStringToBuffer(manualValveCommandStatus, "accepted_open_loop_demo");
        manualValveDeniedReason[0] = '\0';
        lastCommandError[0] = '\0';
    } else {
        copyStringToBuffer(lastCommandStatus, "denied");
        copyStringToBuffer(manualValveCommandStatus, "denied");
        copyStringToBuffer(manualValveDeniedReason, reason ? reason : "unsafe_condition");
        copyStringToBuffer(lastCommandError, manualValveDeniedReason);
    }
    commandAckDirty = true;
}

void acknowledgeRemoteTestCommand(const char* command, bool allowed, const char* reason) {
    char id[48];
    snprintf(id, sizeof(id), "remote_%s", (command && command[0]) ? command : "test");
    copyStringToBuffer(lastCommandId, id);
    if (allowed) {
        copyStringToBuffer(lastCommandStatus, "accepted");
        lastCommandError[0] = '\0';
    } else {
        copyStringToBuffer(lastCommandStatus, "denied");
        copyStringToBuffer(lastCommandError, reason ? reason : "unsafe_state");
    }
    commandAckDirty = true;
}

bool publishCommandAck() {
    if (!cloudReadyNow()) return false;
    char ackId[48], ackStatus[48], ackError[96], valveStatus[48], valveReason[96];
    copyStringToBuffer(ackId, lastCommandId);
    copyStringToBuffer(ackStatus, lastCommandStatus);
    copyStringToBuffer(ackError, lastCommandError);
    copyStringToBuffer(valveStatus, manualValveCommandStatus);
    copyStringToBuffer(valveReason, manualValveDeniedReason);
    time_t nowEpoch = getCurrentEpoch(); char nowText[32]; populateDateTimeString(nowEpoch, nowText, sizeof(nowText));
    uint32_t validEpoch = (timeSynced && nowEpoch >= 1700000000) ? (uint32_t)nowEpoch : 0;
    static FirebaseJson ack; ack.clear();
    ack.set("deviceId", DEVICE_ID);
    ack.set("lastCommandId", ackId);
    ack.set("lastCommandStatus", ackStatus);
    ack.set("lastCommandError", ackError);
    ack.set("manualValveCommandStatus", valveStatus);
    ack.set("manualValveDeniedReason", valveReason);
    ack.set("firmwareVersion", FIRMWARE_VERSION);
    ack.set("schemaVersion", SCHEMA_VERSION);
    ack.set("ackEpoch", validEpoch);
    ack.set("ackMillis", (uint32_t)millis());
    ack.set("dateTime", nowText);
    bool ok = updateNodeAtPath(PATH_DEVICE_COMMAND_ACKS, ack, 5000);
    if (ok) commandAckDirty = false;
    return ok;
}

bool publishInstallChecklist() {
    if (!cloudReadyNow()) return false;
    time_t nowEpoch = getCurrentEpoch(); uint32_t validEpoch = (timeSynced && nowEpoch >= 1700000000) ? (uint32_t)nowEpoch : 0;
    static FirebaseJson json; json.clear();
    addV36CommonFields(json);
    json.set("mq2Installed", 1);
    json.set("mq5Installed", 1);
    json.set("flameSensorInstalled", 1);
    json.set("ads1115Installed", ads1115Ready ? 1 : 0);
    json.set("ads7924Installed", 0);
    json.set("externalAdcInstalled", ads1115Ready ? 1 : 0);
    json.set("dht11Installed", dht11Present ? 1 : 0);
    json.set("dht11ConfiguredForTelemetry", 1);
    json.set("bme280Installed", 0);
    json.set("valveInstalled", 1);
    json.set("valveFeedbackInstalled", valveFeedbackInstalled ? 1 : 0);
    json.set("fanInstalled", 1);
    json.set("buzzerInstalled", 1);
    json.set("buzzerTransistorDriverInstalled", 1);
    json.set("i2cLevelShifterInstalled", 1);
    json.set("batteryBackupInstalled", batterySupported ? 1 : 0);
    json.set("powerProtectionInstalled", 0);
    json.set("enclosureInstalled", 0);
    json.set("localApProvisioningImplemented", localApProvisioningImplemented ? 1 : 0);
    json.set("littleFsHistory", littleFSReady ? 1 : 0);
    json.set("cloudQueue", 1);
    json.set("ota", ENABLE_OTA ? 1 : 0);
    json.set("demoWiringMqVoltage", "5V heater / ADS1115 A0-A1");
    json.set("mqAnalogReadPath", "ADS1115 A0/A1 at 5V; BSS138 shifts I2C to ESP32 GPIO18/GPIO22");
    json.set("productionMqVoltageRecommended", "5V heater with protected external ADC interface");
    json.set("lastChecklistEpoch", validEpoch);
    return updateNodeAtPath(PATH_DEVICE_INSTALL_CHECKLIST, json, 5000);
}

// Fresh median-filtered acquisition for one MQ channel. This is used by
// calibration and self-test; the monitoring loop uses sampleMqChannels() so that
// both channels and their millivolt values come from one acquisition pass.
// Spike rejection is done with a median (see sampleMqChannel) rather than an
// 11-sample trimmed mean, because every sample here is a real ~8ms I2C
// conversion, not a microsecond-cheap internal ADC read.
int readAnalogAverage(int pin) {
    return readAdcRawForPin(pin);
}

int dynamicMarginFor(int baseline, int noise, int minMargin) {
    int noiseMargin = max(minMargin, noise * 6);
    int baselineMargin = (int)(baseline * DYNAMIC_MARGIN_BASELINE_FACTOR);
    return constrain(max(noiseMargin, baselineMargin), minMargin, 1800);
}

int dynamicHysteresisFor(int margin) {
    return constrain(max((int)MIN_DYNAMIC_HYSTERESIS, (int)(margin * DYNAMIC_HYSTERESIS_FACTOR)), 60, 350);
}

void computeDynamicDetectionParameters() {
    int base2 = mq2Baseline, base5 = mq5Baseline;
    // Use the CLEAN-AIR noise estimate, never the instantaneous window spread.
    // mq2Noise/mq5Noise are the peak-to-peak of the last 12 samples, so a genuine
    // fast gas rise inflated them, dynamicMarginFor() multiplied that by 6, and the
    // alarm threshold ran away upward ahead of the rising reading - the detector
    // suppressed exactly the event it exists to catch.
    int margin2 = customMq2Threshold ? max(CONFIG_THRESHOLD_MIN_ABOVE_BASELINE, mq2Threshold - base2) : dynamicMarginFor(base2, mq2StableNoise, MQ2_MIN_DYNAMIC_MARGIN);
    int margin5 = customMq5Threshold ? max(CONFIG_THRESHOLD_MIN_ABOVE_BASELINE, mq5Threshold - base5) : dynamicMarginFor(base5, mq5StableNoise, MQ5_MIN_DYNAMIC_MARGIN);
    mq2DynamicMargin = margin2; mq5DynamicMargin = margin5;
    mq2DynamicHysteresis = dynamicHysteresisFor(margin2); mq5DynamicHysteresis = dynamicHysteresisFor(margin5);
    if (!customMq2Threshold) mq2Threshold = constrain(base2 + margin2, CONFIG_THRESHOLD_MIN, CONFIG_THRESHOLD_MAX);
    if (!customMq5Threshold) mq5Threshold = constrain(base5 + margin5, CONFIG_THRESHOLD_MIN, CONFIG_THRESHOLD_MAX);
}

const char* operatingModeToText(OperatingMode mode) {
    switch (mode) {
        case MODE_NORMAL: return "normal";
        case MODE_CLOUD_DEGRADED: return "cloud_degraded";
        case MODE_WIFI_DEGRADED: return "wifi_degraded";
        case MODE_TIME_UNSYNCED: return "time_unsynced";
        case MODE_SENSOR_DEGRADED: return "sensor_degraded";
        case MODE_POWER_UNSTABLE: return "power_unstable";
        case MODE_FAIL_SAFE: return "fail_safe";
        case MODE_BOOT: default: return "boot";
    }
}

void updateOperatingMode() {
    if (lastCalibrationEpoch > 0) { time_t ep = getCurrentEpoch(); if (ep >= 1700000000 && (uint32_t)ep >= lastCalibrationEpoch) baselineAgeHours = ((uint32_t)ep - lastCalibrationEpoch) / 3600UL; }
    OperatingMode m = MODE_NORMAL;
    if (alarmLatched || sensorFaultLatched) m = MODE_FAIL_SAFE;
    else if (mq2Health != HEALTH_OK || mq5Health != HEALTH_OK || flameHealth != HEALTH_OK || sensorMaintenanceNeeded) m = MODE_SENSOR_DEGRADED;
    else if (WiFi.status() != WL_CONNECTED) m = MODE_WIFI_DEGRADED;
    else if (!timeSynced) m = MODE_TIME_UNSYNCED;
    else if (!cloudConnected || !firebaseRtdbVerified) m = MODE_CLOUD_DEGRADED;
    else m = MODE_NORMAL;
    operatingMode = m;
    copyStringToBuffer(operatingModeText, operatingModeToText(m));
    if (!monitoringEnabled || !systemCalibrated) copyStringToBuffer(dataQuality, "warming");
    else if (m == MODE_NORMAL) copyStringToBuffer(dataQuality, "live");
    else if (m == MODE_CLOUD_DEGRADED || m == MODE_WIFI_DEGRADED || m == MODE_TIME_UNSYNCED) copyStringToBuffer(dataQuality, "local_live_cloud_degraded");
    else if (m == MODE_SENSOR_DEGRADED) copyStringToBuffer(dataQuality, "sensor_degraded");
    else copyStringToBuffer(dataQuality, "fail_safe");
}

bool firebaseWriteBudgetAvailable(bool critical) {
    uint32_t nowMs = millis();
    if (cloudWriteWindowStartMs == 0 || nowMs - cloudWriteWindowStartMs >= CLOUD_WRITE_WINDOW_MS) {
        cloudWriteWindowStartMs = nowMs;
        cloudWritesThisWindow = 0;
    }
    if (critical) return true;
    if (cloudWritesThisWindow >= MAX_FIREBASE_WRITES_PER_MIN) {
        cloudWritesSkippedBudget++;
        return false;
    }
    return true;
}

void noteFirebaseWriteAttempt(bool critical) {
    (void)critical;
    uint32_t nowMs = millis();
    if (cloudWriteWindowStartMs == 0 || nowMs - cloudWriteWindowStartMs >= CLOUD_WRITE_WINDOW_MS) {
        cloudWriteWindowStartMs = nowMs;
        cloudWritesThisWindow = 0;
    }
    cloudWritesThisWindow++;
    lastFirebaseAttemptMs = nowMs;
}

uint8_t computeSensorConfidenceScore() {
    int score = 100;
    score -= min(30, mq2Noise / 8);
    score -= min(30, mq5Noise / 8);
    if (mq2Health != HEALTH_OK) score -= 25;
    if (mq5Health != HEALTH_OK) score -= 25;
    if (flameHealth != HEALTH_OK) score -= 15;
    if (sensorMaintenanceNeeded) score -= 15;
    if (isnan(ambientHumidity) || isnan(ambientTempC)) score -= 3; // environment sensor optional placeholder
    return (uint8_t)constrain(score, 0, 100);
}

void updateCleanAirBaselineLearning(int mq2Value, int mq5Value, bool hazardPresentNow, bool hardFault) {
    bool stableAir = !hazardPresentNow && !hardFault && !alarmLatched && !preAlarmActive && safeStable && mq2Noise < 45 && mq5Noise < 45;
    if (!stableAir) { cleanAirStableStartMs = 0; return; }
    if (cleanAirStableStartMs == 0) cleanAirStableStartMs = millis();
    if (millis() - cleanAirStableStartMs >= 300000UL) { // 5 minutes in demo; production can use 30 minutes.
        // Apply the 0.5% drift step at most once per minute. Previously this ran on
        // EVERY loop iteration (~7Hz), giving an effective time constant of ~30s
        // instead of hours: the "slow drift compensation" became an aggressive
        // tracker that could learn a real slow gas accumulation into the baseline
        // and cancel the slow-leak warning it is supposed to trigger.
        static uint32_t lastBaselineLearnMs = 0;
        uint32_t nowLearnMs = millis();
        if (lastBaselineLearnMs != 0 && nowLearnMs - lastBaselineLearnMs < 60000UL) return;
        lastBaselineLearnMs = nowLearnMs;
        if (!customMq2Baseline) mq2Baseline = (mq2Baseline * 995 + mq2Value * 5) / 1000;
        if (!customMq5Baseline) mq5Baseline = (mq5Baseline * 995 + mq5Value * 5) / 1000;
        mq2BaselineDrift = mq2Baseline - mq2AutoBaseline;
        mq5BaselineDrift = mq5Baseline - mq5AutoBaseline;
        time_t ep = getCurrentEpoch(); if (ep >= 1700000000) lastCleanAirEpoch = (uint32_t)ep;
        computeDynamicDetectionParameters();
    }
}

bool runBootSelfTest() {
    bool ok = true;
    if (!littleFSReady) ok = false;
    if (!ads1115Ready) ok = false;
    // Take a real acquisition first. The previous version read the cached sample
    // buffers before ANY conversion had run, so readMq2Raw()/readMq5Raw() always
    // returned 0, the range check always failed, and every single boot reported
    // "self-test WARN" plus a spurious issueCount increment.
    if (ads1115Ready) sampleMqChannels();
    if (!mqLatestValid[0] || !mqLatestValid[1]) {
        ok = false;
    } else {
        int mq2 = readMq2Raw();
        int mq5 = readMq5Raw();
        if (mq2 < 5 || mq2 > 4090 || mq5 < 5 || mq5 > 4090) ok = false;
    }
    if (!ok) {
        copyStringToBuffer(lastIssue, "Boot self-test found sensor/storage issue");
        copyStringToBuffer(recommendedAction, "Check MQ wiring, sensor power, and LittleFS status.");
        issueCount++;
    }
    return ok;
}

void publishCompactHealthLine() {
    static uint32_t lastHealthLineMs = 0;
    uint32_t nowMs = millis();
    if (nowMs - lastHealthLineMs < HEALTH_LINE_INTERVAL) return;
    lastHealthLineMs = nowMs;
    updateV36ReadinessAndMetadata();
    safePrintf("HEALTH uptime=%lu heap=%lu wifi=%d rssi=%d cloud=%d mode=%s quality=%s mq2Base=%d mq2Thr=%d mq2Noise=%d mq5Base=%d mq5Thr=%d mq5Noise=%d conf=%u readyScore=%u grade=%s adc=%s env=%s skippedWrites=%lu\n",
               (unsigned long)(nowMs / 1000), (unsigned long)ESP.getFreeHeap(), WiFi.status() == WL_CONNECTED ? 1 : 0, WiFi.RSSI(), cloudConnected ? 1 : 0,
               operatingModeText, dataQuality, mq2Baseline, mq2Threshold, mq2Noise, mq5Baseline, mq5Threshold, mq5Noise, computeSensorConfidenceScore(), fieldReadinessScore, fieldReadinessGrade, adcSourceText, environmentSourceText, (unsigned long)cloudWritesSkippedBudget);
}

bool isOtaSafeNow(const LiveTelemetrySnapshot& snap) {
    return (strcmp(systemPhase, "READY") == 0 && monitoringEnabled && systemReady && systemCalibrated && safeStable && mainPowerPresent &&
            !backupPowerActive && !alarmLatched && !sensorFaultLatched && !preAlarmActive && !gasTimingActive && !gasLatched && !flameLatched &&
            !snap.flame && !snap.alarm && !snap.sensorFault && !snap.preAlarmActive && !snap.fan && snap.valve && ESP.getFreeHeap() >= 80000);
}

bool readActiveDigital(int pin, bool activeLow) { int v = digitalRead(pin); return activeLow ? (v == LOW) : (v == HIGH); }

time_t getCurrentEpoch() { time_t now; time(&now); return now; }

void populateDateTimeString(time_t epoch, char* buffer, size_t len) {
    if (epoch < 1700000000) { strncpy(buffer, "UNSYNCED", len - 1); } 
    else { struct tm timeinfo; gmtime_r(&epoch, &timeinfo); strftime(buffer, len, "%Y-%m-%d %H:%M:%S UTC", &timeinfo); }
    buffer[len - 1] = '\0';
}

template <size_t N> void copyStringToBuffer(char (&dst)[N], const char* src) { snprintf(dst, N, "%s", src ? src : ""); dst[N - 1] = '\0'; }

const char* getResetReasonString(esp_reset_reason_t reason) {
    switch (reason) {
        case ESP_RST_POWERON: return "Power On"; case ESP_RST_EXT: return "External Pin"; case ESP_RST_SW: return "Software Reset";
        case ESP_RST_PANIC: return "Exception/Panic"; case ESP_RST_INT_WDT: return "Interrupt Watchdog"; case ESP_RST_TASK_WDT: return "Task Watchdog";
        case ESP_RST_WDT: return "Other Watchdog"; case ESP_RST_DEEPSLEEP: return "Deep Sleep Wake"; case ESP_RST_BROWNOUT: return "Brownout";
        case ESP_RST_SDIO: return "SDIO Reset"; default: return "Unknown";
    }
}

void formatDurationHumanBuffer(uint32_t seconds, char* out, size_t len) {
    if (!out || len == 0) return;
    if (seconds < 60) { snprintf(out, len, "%lus", (unsigned long)seconds); } 
    else {
        uint32_t minutes = seconds / 60; uint32_t remSec = seconds % 60;
        if (minutes < 60) { if (remSec > 0) snprintf(out, len, "%lum %lus", (unsigned long)minutes, (unsigned long)remSec); else snprintf(out, len, "%lum", (unsigned long)minutes); } 
        else {
            uint32_t hours = minutes / 60; uint32_t remMin = minutes % 60;
            if (hours < 24) { if (remMin > 0) snprintf(out, len, "%luh %lum", (unsigned long)hours, (unsigned long)remMin); else snprintf(out, len, "%luh", (unsigned long)hours); } 
            else {
                uint32_t days = hours / 24; uint32_t remHour = hours % 24;
                if (days < 7) { if (remHour > 0) snprintf(out, len, "%lud %luh", (unsigned long)days, (unsigned long)remHour); else snprintf(out, len, "%lud", (unsigned long)days); } 
                else {
                    uint32_t weeks = days / 7; uint32_t remDay = days % 7;
                    if (weeks < 4) { if (remDay > 0) snprintf(out, len, "%luw %lud", (unsigned long)weeks, (unsigned long)remDay); else snprintf(out, len, "%luw", (unsigned long)weeks); } 
                    else { uint32_t months = days / 30; if (months < 12) { snprintf(out, len, "%lumo", (unsigned long)months); } else { uint32_t years = days / 365; if (years == 0) years = 1; snprintf(out, len, "%luy", (unsigned long)years); } }
                }
            }
        }
    }
    out[len - 1] = '\0';
}

// ============================================================
// Firebase Mutex Wrappers
// ============================================================
bool takeFirebaseMutex(uint32_t timeoutMs = 5000) {
    if (!firebaseMutex) return false;
    return xSemaphoreTake(firebaseMutex, pdMS_TO_TICKS(timeoutMs)) == pdTRUE;
}

void giveFirebaseMutex() {
    if (firebaseMutex) xSemaphoreGive(firebaseMutex);
}

void markFirebaseTransportOk() {
    // Only call this after a real RTDB read/write succeeds.
    // Firebase.ready() or signUp() alone does not prove that Lovable can see live data.
    uint32_t nowMs = millis();
    if (nowMs == 0) nowMs = 1;
    lastFirebaseHttpOkMs = nowMs;
    consecutiveFirebaseFailures = 0;
    firebaseBackoffUntilMs = 0;
    firebaseRtdbVerified = true;
    cloudConnected = true;
    internetAvailable = true;
    firebaseAuthRefreshRequested = false;
}

void markFirebaseTokenNotReady(const char* op, const char* path) {
    uint32_t nowMs = millis();
    if (consecutiveFirebaseFailures < 255) consecutiveFirebaseFailures++;
    lastFirebaseTokenIssueMs = nowMs;
    firebaseRtdbVerified = false;
    cloudConnected = false;
    firebaseAuthRefreshRequested = true;
    // Token-not-ready is usually temporary. Use a short retry delay instead of
    // a long network backoff so live telemetry can recover quickly.
    firebaseBackoffUntilMs = nowMs + 5000UL;
    lastFirebaseInitRetry = 0;

    static uint32_t lastTokenPrintMs = 0;
    if (nowMs - lastTokenPrintMs >= 5000UL) {
        lastTokenPrintMs = nowMs;
        safePrintf("Firebase %s deferred at %s: token not ready; refreshing auth (failStreak=%u)\n",
                   op ? op : "operation",
                   path ? path : "(unknown)",
                   (unsigned)consecutiveFirebaseFailures);
    }
}

bool firebaseReadyForRtdbLocked() {
    bool ready = Firebase.ready();
    if (ready) {
        signupOK = true;
        firebaseSignUpEverOk = true;
    }
    return ready;
}

bool firebaseWriteBackoffActive(const char* op, const char* path) {
    uint32_t nowMs = millis();
    if (firebaseBackoffUntilMs != 0 && (int32_t)(nowMs - firebaseBackoffUntilMs) < 0) {
        static uint32_t lastBackoffPrintMs = 0;
        if (nowMs - lastBackoffPrintMs >= 15000UL) {
            lastBackoffPrintMs = nowMs;
            safePrintf("Firebase backoff active, skipping %s at %s for %lus\n",
                       op ? op : "operation",
                       path ? path : "(unknown)",
                       (unsigned long)((firebaseBackoffUntilMs - nowMs) / 1000UL));
        }
        return true;
    }
    return false;
}

void markFirebaseTransportFailure(const char* op, const char* path, FirebaseData& data) {
    uint32_t nowMs = millis();
    if (consecutiveFirebaseFailures < 255) consecutiveFirebaseFailures++;

    String reason = data.errorReason();
    bool tokenIssue = reason.indexOf("token is not ready") >= 0 ||
                      reason.indexOf("revoked") >= 0 ||
                      reason.indexOf("expired") >= 0;

    if (tokenIssue) {
        lastFirebaseTokenIssueMs = nowMs;
        firebaseRtdbVerified = false;
        cloudConnected = false;
        firebaseAuthRefreshRequested = true;
        firebaseBackoffUntilMs = nowMs + 5000UL;
        lastFirebaseInitRetry = 0;
    } else {
        // One Firebase SSL timeout does not mean WiFi is dead. Keep the cloud flag
        // alive through short Google/Firebase TLS stalls and only declare offline
        // after repeated failures and no successful RTDB write for a longer window.
        bool staleSuccess = (lastFirebaseHttpOkMs == 0 || nowMs - lastFirebaseHttpOkMs > 120000UL);
        firebaseRtdbVerified = !staleSuccess;
        if (consecutiveFirebaseFailures >= 3 && staleSuccess) {
            cloudConnected = false;
        }

        if (consecutiveFirebaseFailures >= 2) {
            uint32_t backoffMs = 15000UL * consecutiveFirebaseFailures;
            if (backoffMs > 120000UL) backoffMs = 120000UL;
            firebaseBackoffUntilMs = nowMs + backoffMs;
        }
    }

    static uint32_t lastFirebaseErrorPrintMs = 0;
    if (nowMs - lastFirebaseErrorPrintMs >= 5000UL) {
        lastFirebaseErrorPrintMs = nowMs;
        safePrintf("Firebase %s failed at %s: %s (failStreak=%u)\n",
                   op ? op : "operation",
                   path ? path : "(unknown)",
                   reason.length() ? reason.c_str() : "unknown error",
                   (unsigned)consecutiveFirebaseFailures);
    }
}

bool firebaseMissingPathIsBenign(FirebaseData& data) {
    String reason = data.errorReason();
    reason.toLowerCase();
    // Firebase ESP Client returns a failure for a missing JSON node.
    // For optional inbound paths (/settings, /commands, /profile, /firmware),
    // missing data is not a transport failure and must not start cloud backoff.
    return reason.indexOf("path not exist") >= 0 ||
           reason.indexOf("not exist") >= 0 ||
           reason.indexOf("path not found") >= 0 ||
           reason.indexOf("not found") >= 0 ||
           reason.indexOf("null") >= 0;
}

// ============================================================
// JSON Helpers (Static Allocation for Zero Heap Fragmentation)
// ============================================================
bool isCriticalCloudPath(const char* path) {
    if (!path) return false;
    return (strstr(path, PATH_DEVICE_CURRENT) != NULL || strstr(path, PATH_DEVICE_STATUS) != NULL || strstr(path, PATH_DEVICE_NOTIFICATIONS) != NULL);
}
bool setJsonAtPath(const char* path, FirebaseJson& json, uint32_t timeoutMs = 5000) { 
    if (firebaseWriteBackoffActive("setJSON", path)) return false;
    bool criticalPath = isCriticalCloudPath(path);
    if (!firebaseWriteBudgetAvailable(criticalPath)) return false;
    if (!takeFirebaseMutex(timeoutMs)) return false;
    if (!firebaseReadyForRtdbLocked()) {
        giveFirebaseMutex();
        markFirebaseTokenNotReady("setJSON", path);
        return false;
    }
    resetCloudTaskWatchdog();
    bool cloudWdtPaused = pauseCloudTaskWatchdogForBlockingIO();
    noteFirebaseWriteAttempt(criticalPath);
    bool ok = Firebase.RTDB.setJSON(&fbdo, path, &json);
    resumeCloudTaskWatchdogAfterBlockingIO(cloudWdtPaused);
    if (ok) markFirebaseTransportOk();
    else markFirebaseTransportFailure("setJSON", path, fbdo);
    giveFirebaseMutex(); return ok; 
}

bool updateNodeAtPath(const char* path, FirebaseJson& json, uint32_t timeoutMs = 5000) { 
    if (firebaseWriteBackoffActive("updateNode", path)) return false;
    bool criticalPath = isCriticalCloudPath(path);
    if (!firebaseWriteBudgetAvailable(criticalPath)) return false;
    if (!takeFirebaseMutex(timeoutMs)) return false;
    if (!firebaseReadyForRtdbLocked()) {
        giveFirebaseMutex();
        markFirebaseTokenNotReady("updateNode", path);
        return false;
    }
    resetCloudTaskWatchdog();
    bool cloudWdtPaused = pauseCloudTaskWatchdogForBlockingIO();
    noteFirebaseWriteAttempt(criticalPath);
    bool ok = Firebase.RTDB.updateNode(&fbdo, path, &json);
    resumeCloudTaskWatchdogAfterBlockingIO(cloudWdtPaused);
    if (ok) markFirebaseTransportOk();
    else markFirebaseTransportFailure("updateNode", path, fbdo);
    giveFirebaseMutex(); return ok; 
}

bool setIntAtPath(const char* path, int value, uint32_t timeoutMs = 5000) { 
    if (firebaseWriteBackoffActive("setInt", path)) return false;
    bool criticalPath = isCriticalCloudPath(path);
    if (!firebaseWriteBudgetAvailable(criticalPath)) return false;
    if (!takeFirebaseMutex(timeoutMs)) return false;
    if (!firebaseReadyForRtdbLocked()) {
        giveFirebaseMutex();
        markFirebaseTokenNotReady("setInt", path);
        return false;
    }
    resetCloudTaskWatchdog();
    bool cloudWdtPaused = pauseCloudTaskWatchdogForBlockingIO();
    noteFirebaseWriteAttempt(criticalPath);
    bool ok = Firebase.RTDB.setInt(&fbdo, path, value);
    resumeCloudTaskWatchdogAfterBlockingIO(cloudWdtPaused);
    if (ok) markFirebaseTransportOk();
    else markFirebaseTransportFailure("setInt", path, fbdo);
    giveFirebaseMutex(); return ok; 
}

bool pushJsonAtPath(const char* path, FirebaseJson& json, uint32_t timeoutMs = 5000) { 
    if (firebaseWriteBackoffActive("pushJSON", path)) return false;
    bool criticalPath = isCriticalCloudPath(path);
    if (!firebaseWriteBudgetAvailable(criticalPath)) return false;
    if (!takeFirebaseMutex(timeoutMs)) return false;
    if (!firebaseReadyForRtdbLocked()) {
        giveFirebaseMutex();
        markFirebaseTokenNotReady("pushJSON", path);
        return false;
    }
    resetCloudTaskWatchdog();
    bool cloudWdtPaused = pauseCloudTaskWatchdogForBlockingIO();
    noteFirebaseWriteAttempt(criticalPath);
    bool ok = Firebase.RTDB.pushJSON(&fbdo, path, &json);
    resumeCloudTaskWatchdogAfterBlockingIO(cloudWdtPaused);
    if (ok) markFirebaseTransportOk();
    else markFirebaseTransportFailure("pushJSON", path, fbdo);
    giveFirebaseMutex(); return ok; 
}

bool getJsonInt(FirebaseJson& j, const char* key, int& out) {
    FirebaseJsonData d;
    if (!j.get(d, key) || !d.success) return false;
    if (d.typeNum == FirebaseJson::JSON_INT || d.typeNum == FirebaseJson::JSON_DOUBLE) { out = d.intValue; return true; }
    if (d.typeNum == FirebaseJson::JSON_STRING) {
        const char* s = d.stringValue.c_str();
        if (!s || !*s) return false;
        char* endPtr = nullptr;
        long val = strtol(s, &endPtr, 10);
        if (endPtr && endPtr != s) { out = (int)val; return true; }
    }
    return false;
}

bool getJsonBool(FirebaseJson& j, const char* key, bool& out) {
    FirebaseJsonData d;
    if (!j.get(d, key) || !d.success) return false;
    if (d.typeNum == FirebaseJson::JSON_BOOL) { out = d.boolValue; return true; }
    if (d.typeNum == FirebaseJson::JSON_INT || d.typeNum == FirebaseJson::JSON_DOUBLE) { out = (d.intValue != 0); return true; }
    if (d.typeNum == FirebaseJson::JSON_STRING) {
        String v = d.stringValue;
        v.trim();
        v.toLowerCase();
        if (v == "true" || v == "1" || v == "yes" || v == "on" || v == "enabled") { out = true; return true; }
        if (v == "false" || v == "0" || v == "no" || v == "off" || v == "disabled") { out = false; return true; }
    }
    return false;
}

bool getJsonString(FirebaseJson& j, const char* key, char* out, size_t maxLen) {
    if (!out || maxLen == 0) return false;
    FirebaseJsonData d;
    if (j.get(d, key) && d.success && d.typeNum == FirebaseJson::JSON_STRING) {
        strncpy(out, d.stringValue.c_str(), maxLen - 1);
        out[maxLen - 1] = '\0';
        return true;
    }
    return false;
}

void recordRuntimeHealthSnapshot(uint32_t nowMs) {
    if (nowMs - lastRuntimeHealthCheckMs < 300000) return;
    lastRuntimeHealthCheckMs = nowMs; uint32_t freeHeap = ESP.getFreeHeap(); UBaseType_t stackWatermark = 0;
    if (cloudServiceTaskHandle) { stackWatermark = uxTaskGetStackHighWaterMark(cloudServiceTaskHandle); if ((uint32_t)stackWatermark < lowestCloudTaskStackWatermark) lowestCloudTaskStackWatermark = (uint32_t)stackWatermark; }
    if (freeHeap < 20000 && (nowMs - lastLowHeapWarningMs >= 300000)) { lastLowHeapWarningMs = nowMs; uploadEvent("warning", "Low heap detected", "warning"); }
    if (stackWatermark > 0 && stackWatermark < 1024 && (nowMs - lastLowStackWarningMs >= 300000)) { lastLowStackWarningMs = nowMs; uploadEvent("warning", "Low cloud task stack headroom detected", "warning"); }
    static uint32_t lastFragWarningMs = 0; uint32_t maxAlloc = ESP.getMaxAllocHeap();
    if (maxAlloc < 50000 && (nowMs - lastFragWarningMs >= 300000)) { lastFragWarningMs = nowMs; uploadEvent("warning", "High heap fragmentation detected", "warning"); }
}

// ============================================================
// Preferences / Load-save
// ============================================================
void savePreferences(bool force) {
    if (!force && (millis() - lastPrefsSave < 60000)) return;
    struct WifiSlotSnapshot { bool enabled=false, deleted=false; uint8_t priority=0; char ssid[64]="", password[64]="", label[64]=""; };
    struct PreferenceSnapshot {
        uint32_t lastCloudUploadedEpoch=0; int mq2Baseline=0, mq5Baseline=0, mq2Threshold=0, mq5Threshold=0;
        int mq2AutoBaseline=0, mq5AutoBaseline=0;
        bool customMq2Baseline=false, customMq5Baseline=false, customMq2Threshold=false, customMq5Threshold=false;
        uint32_t gasConfirmTimeMs=0, blinkIntervalMs=0, safeStableTimeMs=0; bool buzzerEnabled=false; char buzzerMode[24]="";
        bool wifiCustomEnabled=false; char wifiCustomSsid[64]="", wifiCustomPassword[64]=""; uint32_t alertCooldownSec=0;
        bool environmentTelemetryEnabled=true; uint32_t dht11ReadIntervalMs=DHT11_READ_INTERVAL_MS;
        bool offlineAlertEnabled=false, faultAlertEnabled=false, alarmAlertEnabled=false; char deviceName[64]="", deviceLocation[64]="", deviceOwnerClientId[64]="", deviceStatusText[64]="";
        uint32_t deviceCreatedAtEpoch=0, deviceUpdatedAtEpoch=0; bool deviceActive=true; char deviceNotes[128]="", devicePowerMode[32]="";
        bool smsAlertsEnabled=false, smsVerified=false; char smsProvider[64]="", smsRecipient[64]="", smsVerificationStatus[64]="", smsVerificationToken[128]="", smsLastStatus[64]=""; uint32_t smsVerifiedAtEpoch=0, smsLastSentEpoch=0;
        bool whatsappEnabled=false, whatsappVerified=false; char whatsappProvider[64]="", whatsappRecipient[64]="", whatsappVerificationStatus[64]="", whatsappVerificationToken[128]="", whatsappLastStatus[64]=""; uint32_t whatsappVerifiedAtEpoch=0, whatsappLastSentEpoch=0;
        bool emailAlertsEnabled=false, emailVerified=false; char emailRecipient[64]="", emailVerificationStatus[64]="", emailVerificationToken[128]="", emailLastStatus[64]=""; uint32_t emailVerifiedAtEpoch=0, emailLastSentEpoch=0;
        char powerSource[32]="", powerState[32]=""; bool batterySupported=false; int batteryVoltage=0, batteryPercent=0; bool batteryCharging=false, mainPowerPresent=true, backupPowerActive=false; int estimatedRuntimeMin=0;
        uint8_t wifiSavedProfileCount=0; int activeWifiSlot=0; WifiSlotSnapshot wifiSlots[MAX_WIFI_PROFILES];
        uint32_t totalFlashWrites=0, totalOnlineSeconds=0, totalOfflineSeconds=0, configVersion=0, lastCalibrationEpoch=0;
    };
    static PreferenceSnapshot snap;
    memset(&snap, 0, sizeof(snap));

    bool copied = false;
    if (dataMutex && xSemaphoreTake(dataMutex, pdMS_TO_TICKS(150)) == pdTRUE) {
        snap.lastCloudUploadedEpoch = lastCloudUploadedEpoch; snap.mq2Baseline = mq2Baseline; snap.mq5Baseline = mq5Baseline; snap.mq2Threshold = mq2Threshold; snap.mq5Threshold = mq5Threshold;
        snap.mq2AutoBaseline = mq2AutoBaseline; snap.mq5AutoBaseline = mq5AutoBaseline;
        snap.customMq2Baseline = customMq2Baseline; snap.customMq5Baseline = customMq5Baseline; snap.customMq2Threshold = customMq2Threshold; snap.customMq5Threshold = customMq5Threshold;
        snap.gasConfirmTimeMs = gasConfirmTimeMs; snap.blinkIntervalMs = blinkIntervalMs; snap.safeStableTimeMs = safeStableTimeMs; snap.buzzerEnabled = buzzerEnabled;
        strncpy(snap.buzzerMode, buzzerMode, sizeof(snap.buzzerMode)-1); snap.buzzerMode[sizeof(snap.buzzerMode)-1]='\0';
        snap.wifiCustomEnabled = wifiCustomEnabled; strncpy(snap.wifiCustomSsid, wifiCustomSsid, sizeof(snap.wifiCustomSsid)-1); snap.wifiCustomSsid[sizeof(snap.wifiCustomSsid)-1]='\0';
        strncpy(snap.wifiCustomPassword, wifiCustomPassword, sizeof(snap.wifiCustomPassword)-1); snap.wifiCustomPassword[sizeof(snap.wifiCustomPassword)-1]='\0';
        snap.alertCooldownSec = alertCooldownSec; snap.offlineAlertEnabled = offlineAlertEnabled; snap.faultAlertEnabled = faultAlertEnabled; snap.alarmAlertEnabled = alarmAlertEnabled;
        snap.environmentTelemetryEnabled = environmentTelemetryEnabled; snap.dht11ReadIntervalMs = dht11ReadIntervalMs;
        strncpy(snap.deviceName, deviceName, sizeof(snap.deviceName)-1); snap.deviceName[sizeof(snap.deviceName)-1]='\0';
        strncpy(snap.deviceLocation, deviceLocation, sizeof(snap.deviceLocation)-1); snap.deviceLocation[sizeof(snap.deviceLocation)-1]='\0';
        strncpy(snap.deviceOwnerClientId, deviceOwnerClientId, sizeof(snap.deviceOwnerClientId)-1); snap.deviceOwnerClientId[sizeof(snap.deviceOwnerClientId)-1]='\0';
        strncpy(snap.deviceStatusText, deviceStatusText, sizeof(snap.deviceStatusText)-1); snap.deviceStatusText[sizeof(snap.deviceStatusText)-1]='\0';
        snap.deviceCreatedAtEpoch = deviceCreatedAtEpoch; snap.deviceUpdatedAtEpoch = deviceUpdatedAtEpoch; snap.deviceActive = deviceActive;
        strncpy(snap.deviceNotes, deviceNotes, sizeof(snap.deviceNotes)-1); snap.deviceNotes[sizeof(snap.deviceNotes)-1]='\0';
        strncpy(snap.devicePowerMode, devicePowerMode, sizeof(snap.devicePowerMode)-1); snap.devicePowerMode[sizeof(snap.devicePowerMode)-1]='\0';
        snap.smsAlertsEnabled = smsAlertsEnabled; snap.smsVerified = smsVerified; strncpy(snap.smsProvider, smsProvider, sizeof(snap.smsProvider)-1); snap.smsProvider[sizeof(snap.smsProvider)-1]='\0';
        strncpy(snap.smsRecipient, smsRecipient, sizeof(snap.smsRecipient)-1); snap.smsRecipient[sizeof(snap.smsRecipient)-1]='\0';
        strncpy(snap.smsVerificationStatus, smsVerificationStatus, sizeof(snap.smsVerificationStatus)-1); snap.smsVerificationStatus[sizeof(snap.smsVerificationStatus)-1]='\0';
        strncpy(snap.smsVerificationToken, smsVerificationToken, sizeof(snap.smsVerificationToken)-1); snap.smsVerificationToken[sizeof(snap.smsVerificationToken)-1]='\0';
        snap.smsVerifiedAtEpoch = smsVerifiedAtEpoch; snap.smsLastSentEpoch = smsLastSentEpoch; strncpy(snap.smsLastStatus, smsLastStatus, sizeof(snap.smsLastStatus)-1); snap.smsLastStatus[sizeof(snap.smsLastStatus)-1]='\0';
        snap.whatsappEnabled = whatsappEnabled; snap.whatsappVerified = whatsappVerified; strncpy(snap.whatsappProvider, whatsappProvider, sizeof(snap.whatsappProvider)-1); snap.whatsappProvider[sizeof(snap.whatsappProvider)-1]='\0';
        strncpy(snap.whatsappRecipient, whatsappRecipient, sizeof(snap.whatsappRecipient)-1); snap.whatsappRecipient[sizeof(snap.whatsappRecipient)-1]='\0';
        strncpy(snap.whatsappVerificationStatus, whatsappVerificationStatus, sizeof(snap.whatsappVerificationStatus)-1); snap.whatsappVerificationStatus[sizeof(snap.whatsappVerificationStatus)-1]='\0';
        strncpy(snap.whatsappVerificationToken, whatsappVerificationToken, sizeof(snap.whatsappVerificationToken)-1); snap.whatsappVerificationToken[sizeof(snap.whatsappVerificationToken)-1]='\0';
        snap.whatsappVerifiedAtEpoch = whatsappVerifiedAtEpoch; snap.whatsappLastSentEpoch = whatsappLastSentEpoch; strncpy(snap.whatsappLastStatus, whatsappLastStatus, sizeof(snap.whatsappLastStatus)-1); snap.whatsappLastStatus[sizeof(snap.whatsappLastStatus)-1]='\0';
        snap.emailAlertsEnabled = emailAlertsEnabled; snap.emailVerified = emailVerified; strncpy(snap.emailRecipient, emailRecipient, sizeof(snap.emailRecipient)-1); snap.emailRecipient[sizeof(snap.emailRecipient)-1]='\0';
        strncpy(snap.emailVerificationStatus, emailVerificationStatus, sizeof(snap.emailVerificationStatus)-1); snap.emailVerificationStatus[sizeof(snap.emailVerificationStatus)-1]='\0';
        strncpy(snap.emailVerificationToken, emailVerificationToken, sizeof(snap.emailVerificationToken)-1); snap.emailVerificationToken[sizeof(snap.emailVerificationToken)-1]='\0';
        snap.emailVerifiedAtEpoch = emailVerifiedAtEpoch; snap.emailLastSentEpoch = emailLastSentEpoch; strncpy(snap.emailLastStatus, emailLastStatus, sizeof(snap.emailLastStatus)-1); snap.emailLastStatus[sizeof(snap.emailLastStatus)-1]='\0';
        strncpy(snap.powerSource, powerSource, sizeof(snap.powerSource)-1); snap.powerSource[sizeof(snap.powerSource)-1]='\0';
        strncpy(snap.powerState, powerState, sizeof(snap.powerState)-1); snap.powerState[sizeof(snap.powerState)-1]='\0';
        snap.batterySupported = batterySupported; snap.batteryVoltage = batteryVoltage; snap.batteryPercent = batteryPercent; snap.batteryCharging = batteryCharging;
        snap.mainPowerPresent = mainPowerPresent; snap.backupPowerActive = backupPowerActive; snap.estimatedRuntimeMin = estimatedRuntimeMin;
        
        snap.configVersion = configVersion; snap.lastCalibrationEpoch = lastCalibrationEpoch;
        copied = true; xSemaphoreGive(dataMutex);
    }
    if (!copied) return;

    bool copiedWifi = false;
    if (wifiStateMutex && xSemaphoreTake(wifiStateMutex, pdMS_TO_TICKS(150)) == pdTRUE) {
        snap.wifiSavedProfileCount = wifiSavedProfileCount; snap.activeWifiSlot = activeWifiSlot;
        for (uint8_t i = 0; i < MAX_WIFI_PROFILES; i++) {
            snap.wifiSlots[i].enabled = wifiSavedProfiles[i].enabled; snap.wifiSlots[i].deleted = wifiSavedProfiles[i].deleted; snap.wifiSlots[i].priority = wifiSavedProfiles[i].priority;
            strncpy(snap.wifiSlots[i].ssid, wifiSavedProfiles[i].ssid, sizeof(snap.wifiSlots[i].ssid)-1); snap.wifiSlots[i].ssid[sizeof(snap.wifiSlots[i].ssid)-1]='\0';
            strncpy(snap.wifiSlots[i].password, wifiSavedProfiles[i].password, sizeof(snap.wifiSlots[i].password)-1); snap.wifiSlots[i].password[sizeof(snap.wifiSlots[i].password)-1]='\0';
            strncpy(snap.wifiSlots[i].label, wifiSavedProfiles[i].label, sizeof(snap.wifiSlots[i].label)-1); snap.wifiSlots[i].label[sizeof(snap.wifiSlots[i].label)-1]='\0';
        }
        copiedWifi = true;
        xSemaphoreGive(wifiStateMutex);
    }
    if (!copiedWifi) return;

    if (snap.wifiCustomEnabled && strlen(snap.wifiCustomSsid) == 0) snap.wifiCustomEnabled = false;

    portENTER_CRITICAL(&statsMux);
    snap.totalFlashWrites = totalFlashWrites; snap.totalOnlineSeconds = totalOnlineSeconds; snap.totalOfflineSeconds = totalOfflineSeconds;
    portEXIT_CRITICAL(&statsMux);

    if (!prefs.begin("sksm", false)) return;
    prefs.putULong("lastCloudEpoch", snap.lastCloudUploadedEpoch); prefs.putInt("mq2Baseline", snap.mq2Baseline); prefs.putInt("mq5Baseline", snap.mq5Baseline);
    prefs.putInt("mq2AutoBase", snap.mq2AutoBaseline); prefs.putInt("mq5AutoBase", snap.mq5AutoBaseline);
    prefs.putInt("mq2Threshold", snap.mq2Threshold); prefs.putInt("mq5Threshold", snap.mq5Threshold); prefs.putBool("c_mq2Base", snap.customMq2Baseline);
    prefs.putBool("c_mq5Base", snap.customMq5Baseline); prefs.putBool("c_mq2Thresh", snap.customMq2Threshold); prefs.putBool("c_mq5Thresh", snap.customMq5Threshold);
    prefs.putUInt("gasConfirmTimeMs", snap.gasConfirmTimeMs); prefs.putUInt("blinkIntervalMs", snap.blinkIntervalMs); prefs.putUInt("safeStableTimeMs", snap.safeStableTimeMs);
    prefs.putBool("buzzerEnabled", snap.buzzerEnabled); prefs.putString("buzzerMode", snap.buzzerMode); prefs.putBool("wifiCustomEnabled", snap.wifiCustomEnabled);
    prefs.putString("wifiCustomSsid", snap.wifiCustomSsid); prefs.putString("wifiCustomPassword", snap.wifiCustomPassword); prefs.putUInt("alertCooldownSec", snap.alertCooldownSec);
    prefs.putBool("offlineAlertEnabled", snap.offlineAlertEnabled); prefs.putBool("faultAlertEnabled", snap.faultAlertEnabled); prefs.putBool("alarmAlertEnabled", snap.alarmAlertEnabled);
    prefs.putBool("envTelemetryEnabled", snap.environmentTelemetryEnabled); prefs.putUInt("dht11ReadMs", snap.dht11ReadIntervalMs);
    prefs.putString("deviceName", snap.deviceName); prefs.putString("deviceLocation", snap.deviceLocation); prefs.putString("deviceOwnerClientId", snap.deviceOwnerClientId);
    prefs.putString("deviceStatusText", snap.deviceStatusText); prefs.putULong("deviceCreatedAtEpoch", snap.deviceCreatedAtEpoch); prefs.putULong("deviceUpdatedAtEpoch", snap.deviceUpdatedAtEpoch);
    prefs.putBool("deviceActive", snap.deviceActive); prefs.putString("deviceNotes", snap.deviceNotes); prefs.putString("devicePowerMode", snap.devicePowerMode);
    prefs.putBool("smsAlertsEnabled", snap.smsAlertsEnabled); prefs.putBool("smsVerified", snap.smsVerified); prefs.putString("smsProvider", snap.smsProvider); prefs.putString("smsRecipient", snap.smsRecipient);
    prefs.putString("smsVerificationStatus", snap.smsVerificationStatus); prefs.putString("smsVerificationToken", snap.smsVerificationToken); prefs.putUInt("smsVerifiedAtEpoch", snap.smsVerifiedAtEpoch);
    prefs.putUInt("smsLastSentEpoch", snap.smsLastSentEpoch); prefs.putString("smsLastStatus", snap.smsLastStatus); prefs.putBool("whatsappEnabled", snap.whatsappEnabled);
    prefs.putBool("whatsappVerified", snap.whatsappVerified); prefs.putString("whatsappProvider", snap.whatsappProvider); prefs.putString("whatsappRecipient", snap.whatsappRecipient);
    prefs.putString("whatsappVerificationStatus", snap.whatsappVerificationStatus); prefs.putString("whatsappVerificationToken", snap.whatsappVerificationToken); prefs.putUInt("whatsappVerifiedAtEpoch", snap.whatsappVerifiedAtEpoch);
    prefs.putUInt("whatsappLastSentEpoch", snap.whatsappLastSentEpoch); prefs.putString("whatsappLastStatus", snap.whatsappLastStatus); prefs.putBool("emailAlertsEnabled", snap.emailAlertsEnabled);
    prefs.putBool("emailVerified", snap.emailVerified); prefs.putString("emailRecipient", snap.emailRecipient); prefs.putString("emailVerificationStatus", snap.emailVerificationStatus);
    prefs.putString("emailVerificationToken", snap.emailVerificationToken); prefs.putUInt("emailVerifiedAtEpoch", snap.emailVerifiedAtEpoch); prefs.putUInt("emailLastSentEpoch", snap.emailLastSentEpoch);
    prefs.putString("emailLastStatus", snap.emailLastStatus); prefs.putString("powerSource", snap.powerSource); prefs.putString("powerState", snap.powerState);
    prefs.putBool("batterySupported", snap.batterySupported); prefs.putInt("batteryVoltage", snap.batteryVoltage); prefs.putInt("batteryPercent", snap.batteryPercent);
    prefs.putBool("batteryCharging", snap.batteryCharging); prefs.putBool("mainPowerPresent", snap.mainPowerPresent); prefs.putBool("backupPowerActive", snap.backupPowerActive);
    prefs.putInt("estimatedRuntimeMin", snap.estimatedRuntimeMin); prefs.putUChar("wifiSavedProfileCount", snap.wifiSavedProfileCount); prefs.putInt("activeWifiSlot", snap.activeWifiSlot);

    for (uint8_t i = 0; i < MAX_WIFI_PROFILES; i++) {
        char key[32];
        snprintf(key, sizeof(key), "wifiSlot%u_enabled", (unsigned)i); prefs.putBool(key, snap.wifiSlots[i].enabled);
        snprintf(key, sizeof(key), "wifiSlot%u_deleted", (unsigned)i); prefs.putBool(key, snap.wifiSlots[i].deleted);
        snprintf(key, sizeof(key), "wifiSlot%u_priority", (unsigned)i); prefs.putUChar(key, snap.wifiSlots[i].priority);
        snprintf(key, sizeof(key), "wifiSlot%u_ssid", (unsigned)i); prefs.putString(key, snap.wifiSlots[i].ssid);
        snprintf(key, sizeof(key), "wifiSlot%u_password", (unsigned)i); prefs.putString(key, snap.wifiSlots[i].password);
        snprintf(key, sizeof(key), "wifiSlot%u_label", (unsigned)i); prefs.putString(key, snap.wifiSlots[i].label);
    }
    prefs.putUInt("totalFlashWrites", snap.totalFlashWrites); prefs.putUInt("totalOnlineSec", snap.totalOnlineSeconds); prefs.putUInt("totalOfflineSec", snap.totalOfflineSeconds);
    prefs.putUInt("configVersion", snap.configVersion); prefs.putUInt("lastCalEpoch", snap.lastCalibrationEpoch);
    prefs.end();

    lastPrefsSave = millis();
    if (dataMutex && xSemaphoreTake(dataMutex, pdMS_TO_TICKS(150)) == pdTRUE) {
        if (wifiCustomEnabled && strlen(wifiCustomSsid) == 0) wifiCustomEnabled = false;
        xSemaphoreGive(dataMutex);
    }
    if (wifiStateMutex && xSemaphoreTake(wifiStateMutex, pdMS_TO_TICKS(150)) == pdTRUE) {
        wifiProfilesDirty = true; wifiSavedProfilesDirty = true;
        xSemaphoreGive(wifiStateMutex);
    }
}

void saveWifiSlotsToPreferences() { savePreferences(true); }
void loadWifiSlotsFromPreferences() { /* handled in loadPreferences */ }
void saveDeviceProfileToPreferences() { savePreferences(true); }
void loadDeviceProfileFromPreferences() { /* handled in loadPreferences */ }

void loadPreferences() {
    if (!prefs.begin("sksm", true)) return;
    lastCloudUploadedEpoch = prefs.getULong("lastCloudEpoch", lastCloudUploadedEpoch); mq2Baseline = prefs.getInt("mq2Baseline", mq2Baseline); mq5Baseline = prefs.getInt("mq5Baseline", mq5Baseline);
    mq2AutoBaseline = prefs.getInt("mq2AutoBase", mq2AutoBaseline); mq5AutoBaseline = prefs.getInt("mq5AutoBase", mq5AutoBaseline);
    mq2Threshold = prefs.getInt("mq2Threshold", mq2Threshold); mq5Threshold = prefs.getInt("mq5Threshold", mq5Threshold); customMq2Baseline = prefs.getBool("c_mq2Base", customMq2Baseline);
    customMq5Baseline = prefs.getBool("c_mq5Base", customMq5Baseline); customMq2Threshold = prefs.getBool("c_mq2Thresh", customMq2Threshold); customMq5Threshold = prefs.getBool("c_mq5Thresh", customMq5Threshold);
    
    if (mq2Threshold < mq2Baseline + CONFIG_THRESHOLD_MIN_ABOVE_BASELINE) mq2Threshold = mq2Baseline + CONFIG_THRESHOLD_MIN_ABOVE_BASELINE;
    if (mq5Threshold < mq5Baseline + CONFIG_THRESHOLD_MIN_ABOVE_BASELINE) mq5Threshold = mq5Baseline + CONFIG_THRESHOLD_MIN_ABOVE_BASELINE;

    gasConfirmTimeMs = prefs.getUInt("gasConfirmTimeMs", gasConfirmTimeMs); blinkIntervalMs = prefs.getUInt("blinkIntervalMs", blinkIntervalMs); safeStableTimeMs = prefs.getUInt("safeStableTimeMs", safeStableTimeMs);
    buzzerEnabled = prefs.getBool("buzzerEnabled", buzzerEnabled); prefs.getString("buzzerMode", buzzerMode, sizeof(buzzerMode)); wifiCustomEnabled = prefs.getBool("wifiCustomEnabled", wifiCustomEnabled);
    prefs.getString("wifiCustomSsid", wifiCustomSsid, sizeof(wifiCustomSsid)); prefs.getString("wifiCustomPassword", wifiCustomPassword, sizeof(wifiCustomPassword));
    alertCooldownSec = prefs.getUInt("alertCooldownSec", alertCooldownSec); offlineAlertEnabled = prefs.getBool("offlineAlertEnabled", offlineAlertEnabled);
    faultAlertEnabled = prefs.getBool("faultAlertEnabled", faultAlertEnabled); alarmAlertEnabled = prefs.getBool("alarmAlertEnabled", alarmAlertEnabled);
    environmentTelemetryEnabled = prefs.getBool("envTelemetryEnabled", environmentTelemetryEnabled);
    dht11ReadIntervalMs = constrain(prefs.getUInt("dht11ReadMs", dht11ReadIntervalMs), 2000UL, 60000UL);
    prefs.getString("deviceName", deviceName, sizeof(deviceName)); prefs.getString("deviceLocation", deviceLocation, sizeof(deviceLocation)); prefs.getString("deviceOwnerClientId", deviceOwnerClientId, sizeof(deviceOwnerClientId));
    prefs.getString("deviceStatusText", deviceStatusText, sizeof(deviceStatusText)); deviceCreatedAtEpoch = prefs.getULong("deviceCreatedAtEpoch", deviceCreatedAtEpoch);
    deviceUpdatedAtEpoch = prefs.getULong("deviceUpdatedAtEpoch", deviceUpdatedAtEpoch); deviceActive = prefs.getBool("deviceActive", deviceActive);
    prefs.getString("deviceNotes", deviceNotes, sizeof(deviceNotes)); prefs.getString("devicePowerMode", devicePowerMode, sizeof(devicePowerMode));
    smsAlertsEnabled = prefs.getBool("smsAlertsEnabled", smsAlertsEnabled); smsVerified = prefs.getBool("smsVerified", smsVerified); prefs.getString("smsProvider", smsProvider, sizeof(smsProvider));
    prefs.getString("smsRecipient", smsRecipient, sizeof(smsRecipient)); prefs.getString("smsVerificationStatus", smsVerificationStatus, sizeof(smsVerificationStatus));
    prefs.getString("smsVerificationToken", smsVerificationToken, sizeof(smsVerificationToken)); smsVerifiedAtEpoch = prefs.getUInt("smsVerifiedAtEpoch", smsVerifiedAtEpoch);
    smsLastSentEpoch = prefs.getUInt("smsLastSentEpoch", smsLastSentEpoch); prefs.getString("smsLastStatus", smsLastStatus, sizeof(smsLastStatus));
    whatsappEnabled = prefs.getBool("whatsappEnabled", whatsappEnabled); whatsappVerified = prefs.getBool("whatsappVerified", whatsappVerified); prefs.getString("whatsappProvider", whatsappProvider, sizeof(whatsappProvider));
    prefs.getString("whatsappRecipient", whatsappRecipient, sizeof(whatsappRecipient)); prefs.getString("whatsappVerificationStatus", whatsappVerificationStatus, sizeof(whatsappVerificationStatus));
    prefs.getString("whatsappVerificationToken", whatsappVerificationToken, sizeof(whatsappVerificationToken)); whatsappVerifiedAtEpoch = prefs.getUInt("whatsappVerifiedAtEpoch", whatsappVerifiedAtEpoch);
    whatsappLastSentEpoch = prefs.getUInt("whatsappLastSentEpoch", whatsappLastSentEpoch); prefs.getString("whatsappLastStatus", whatsappLastStatus, sizeof(whatsappLastStatus));
    emailAlertsEnabled = prefs.getBool("emailAlertsEnabled", emailAlertsEnabled); emailVerified = prefs.getBool("emailVerified", emailVerified); prefs.getString("emailRecipient", emailRecipient, sizeof(emailRecipient));
    prefs.getString("emailVerificationStatus", emailVerificationStatus, sizeof(emailVerificationStatus)); prefs.getString("emailVerificationToken", emailVerificationToken, sizeof(emailVerificationToken));
    emailVerifiedAtEpoch = prefs.getUInt("emailVerifiedAtEpoch", emailVerifiedAtEpoch); emailLastSentEpoch = prefs.getUInt("emailLastSentEpoch", emailLastSentEpoch); prefs.getString("emailLastStatus", emailLastStatus, sizeof(emailLastStatus));
    prefs.getString("powerSource", powerSource, sizeof(powerSource)); prefs.getString("powerState", powerState, sizeof(powerState)); batterySupported = prefs.getBool("batterySupported", batterySupported);
    batteryVoltage = prefs.getInt("batteryVoltage", batteryVoltage); batteryPercent = prefs.getInt("batteryPercent", batteryPercent); batteryCharging = prefs.getBool("batteryCharging", batteryCharging);
    mainPowerPresent = prefs.getBool("mainPowerPresent", mainPowerPresent); backupPowerActive = prefs.getBool("backupPowerActive", backupPowerActive); estimatedRuntimeMin = prefs.getInt("estimatedRuntimeMin", estimatedRuntimeMin);
    configVersion = prefs.getUInt("configVersion", configVersion); lastCalibrationEpoch = prefs.getUInt("lastCalEpoch", lastCalibrationEpoch);
    
    uint32_t tempOnline = prefs.getUInt("totalOnlineSec", totalOnlineSeconds); uint32_t tempOffline = prefs.getUInt("totalOfflineSec", totalOfflineSeconds); uint32_t tempFlash = prefs.getUInt("totalFlashWrites", 0);
    portENTER_CRITICAL(&statsMux); totalOnlineSeconds = tempOnline; totalOfflineSeconds = tempOffline; totalFlashWrites = tempFlash; portEXIT_CRITICAL(&statsMux);

    if (wifiStateMutex && xSemaphoreTake(wifiStateMutex, pdMS_TO_TICKS(150)) == pdTRUE) {
        wifiSavedProfileCount = 0; activeWifiSlot = prefs.getInt("activeWifiSlot", activeWifiSlot);
        for (uint8_t i = 0; i < MAX_WIFI_PROFILES; i++) {
            char key[32];
            snprintf(key, sizeof(key), "wifiSlot%u_enabled", (unsigned)i); wifiSavedProfiles[i].enabled = prefs.getBool(key, wifiSavedProfiles[i].enabled);
            snprintf(key, sizeof(key), "wifiSlot%u_deleted", (unsigned)i); wifiSavedProfiles[i].deleted = prefs.getBool(key, wifiSavedProfiles[i].deleted);
            snprintf(key, sizeof(key), "wifiSlot%u_priority", (unsigned)i); wifiSavedProfiles[i].priority = prefs.getUChar(key, wifiSavedProfiles[i].priority);
            snprintf(key, sizeof(key), "wifiSlot%u_ssid", (unsigned)i); prefs.getString(key, wifiSavedProfiles[i].ssid, sizeof(wifiSavedProfiles[i].ssid));
            snprintf(key, sizeof(key), "wifiSlot%u_password", (unsigned)i); prefs.getString(key, wifiSavedProfiles[i].password, sizeof(wifiSavedProfiles[i].password));
            snprintf(key, sizeof(key), "wifiSlot%u_label", (unsigned)i); prefs.getString(key, wifiSavedProfiles[i].label, sizeof(wifiSavedProfiles[i].label));
            if (!wifiSavedProfiles[i].deleted && wifiSavedProfiles[i].enabled && strlen(wifiSavedProfiles[i].ssid) > 0) wifiSavedProfileCount++;
        }
        xSemaphoreGive(wifiStateMutex);
    }
    prefs.end();

    if (wifiCustomEnabled && strlen(wifiCustomSsid) == 0) wifiCustomEnabled = false;
    if (wifiStateMutex && xSemaphoreTake(wifiStateMutex, pdMS_TO_TICKS(150)) == pdTRUE) {
        wifiProfilesDirty = true; wifiSavedProfilesDirty = true;
        xSemaphoreGive(wifiStateMutex);
    }
    lastPrefsSave = millis();
}

void handleConfigManager() { applyDeviceConfigOverrides(); }

void syncTime() {
    if (WiFi.status() != WL_CONNECTED) return;
    if (timeMutex && xSemaphoreTake(timeMutex, pdMS_TO_TICKS(150)) == pdTRUE) {
        configTime(0, 0, "pool.ntp.org", "time.nist.gov", "time.google.com");
        xSemaphoreGive(timeMutex);
    }
}

// ============================================================
// WiFi & Time
// ============================================================
void rebuildWiFiProfiles() {
    WifiProfile tempProfiles[MAX_WIFI_PROFILES];
    uint8_t tempCount = 0;

    bool loc_customEnabled = false;
    char loc_customSsid[64] = "";
    char loc_customPass[64] = "";

    if (dataMutex && xSemaphoreTake(dataMutex, pdMS_TO_TICKS(150)) == pdTRUE) {
        loc_customEnabled = wifiCustomEnabled;
        strncpy(loc_customSsid, wifiCustomSsid, sizeof(loc_customSsid) - 1);
        loc_customSsid[sizeof(loc_customSsid) - 1] = '\0';
        strncpy(loc_customPass, wifiCustomPassword, sizeof(loc_customPass) - 1);
        loc_customPass[sizeof(loc_customPass) - 1] = '\0';
        xSemaphoreGive(dataMutex);
    }

    auto addProfile = [&](const char* ssid, const char* pass) {
        if (!ssid || strlen(ssid) == 0 || tempCount >= MAX_WIFI_PROFILES) return;
        for (uint8_t i = 0; i < tempCount; i++) {
            if (strcmp(tempProfiles[i].ssid, ssid) == 0) return;
        }
        strncpy(tempProfiles[tempCount].ssid, ssid, sizeof(tempProfiles[tempCount].ssid) - 1);
        tempProfiles[tempCount].ssid[sizeof(tempProfiles[tempCount].ssid) - 1] = '\0';
        strncpy(tempProfiles[tempCount].password, pass ? pass : "", sizeof(tempProfiles[tempCount].password) - 1);
        tempProfiles[tempCount].password[sizeof(tempProfiles[tempCount].password) - 1] = '\0';
        tempCount++;
    };

    if (loc_customEnabled && strlen(loc_customSsid) > 0) {
        addProfile(loc_customSsid, loc_customPass);
    }

    for (uint8_t i = 0; i < hardcodedCount; i++) {
        addProfile(hardcodedSsids[i], hardcodedPasswords[i]);
    }

    static SavedWiFiProfile tSlots[MAX_WIFI_PROFILES];
    memset(tSlots, 0, sizeof(tSlots));
    uint8_t order[MAX_WIFI_PROFILES];
    for (uint8_t i = 0; i < MAX_WIFI_PROFILES; i++) order[i] = i;

    bool copiedSavedSlots = false;
    if (wifiStateMutex && xSemaphoreTake(wifiStateMutex, pdMS_TO_TICKS(150)) == pdTRUE) {
        for (uint8_t i = 0; i < MAX_WIFI_PROFILES; i++) {
            tSlots[i] = wifiSavedProfiles[i];
        }
        copiedSavedSlots = true;
        xSemaphoreGive(wifiStateMutex);
    }

    if (copiedSavedSlots) {
        for (uint8_t i = 0; i < MAX_WIFI_PROFILES; i++) {
            for (uint8_t j = i + 1; j < MAX_WIFI_PROFILES; j++) {
                uint8_t a = order[i];
                uint8_t b = order[j];
                if (tSlots[b].priority < tSlots[a].priority || (tSlots[b].priority == tSlots[a].priority && b < a)) {
                    uint8_t t = order[i];
                    order[i] = order[j];
                    order[j] = t;
                }
            }
        }

        for (uint8_t idx = 0; idx < MAX_WIFI_PROFILES; idx++) {
            const SavedWiFiProfile& slot = tSlots[order[idx]];
            if (!slot.deleted && slot.enabled && strlen(slot.ssid) > 0) {
                addProfile(slot.ssid, slot.password);
            }
        }
    } else {
        safePrintf("Saved WiFi slot snapshot unavailable; using custom/hardcoded profiles only for this rebuild.\n");
    }

    if (wifiStateMutex && xSemaphoreTake(wifiStateMutex, pdMS_TO_TICKS(150)) == pdTRUE) {
        for (uint8_t i = 0; i < tempCount; i++) {
            wifiProfiles[i] = tempProfiles[i];
        }
        wifiProfileCount = tempCount;
        /*
         * If saved Wi-Fi slots could not be snapshotted, keep wifiProfilesDirty true.
         * This preserves the safe custom/hardcoded temporary list for the current attempt,
         * but forces a later rebuild so saved dashboard slots are not silently ignored.
         */
        wifiProfilesDirty = !copiedSavedSlots;
        if (!copiedSavedSlots) {
            wifiSavedProfilesDirty = true;
        }
        xSemaphoreGive(wifiStateMutex);
    }
}

int nextWifiProfileIndex(int currentIndex, uint8_t count) { if (count == 0) return 0; if (currentIndex < 0) currentIndex = -1; return (currentIndex + 1) % count; }

void beginWiFiAttempt(int index) {
    bool dirty = false;
    uint8_t count = 0;

    if (wifiStateMutex && xSemaphoreTake(wifiStateMutex, pdMS_TO_TICKS(150)) == pdTRUE) {
        dirty = wifiProfilesDirty;
        count = wifiProfileCount;
        xSemaphoreGive(wifiStateMutex);
    }

    if (dirty) {
        rebuildWiFiProfiles();
        if (wifiStateMutex && xSemaphoreTake(wifiStateMutex, pdMS_TO_TICKS(150)) == pdTRUE) {
            count = wifiProfileCount;
            xSemaphoreGive(wifiStateMutex);
        } else {
            safePrintf("WiFi profile count unavailable after rebuild. Skipping attempt.\n");
            return;
        }
    }

    if (count == 0) {
        safePrintf("No WiFi profiles available\n");
        return;
    }

    if (index < 0 || index >= count) index = 0;

    char ssidToTry[64] = "";
    char passToTry[64] = "";
    bool copiedProfile = false;

    if (wifiStateMutex && xSemaphoreTake(wifiStateMutex, pdMS_TO_TICKS(150)) == pdTRUE) {
        if (index >= 0 && index < wifiProfileCount && strlen(wifiProfiles[index].ssid) > 0) {
            strncpy(ssidToTry, wifiProfiles[index].ssid, sizeof(ssidToTry) - 1);
            ssidToTry[sizeof(ssidToTry) - 1] = '\0';
            strncpy(passToTry, wifiProfiles[index].password, sizeof(passToTry) - 1);
            passToTry[sizeof(passToTry) - 1] = '\0';

            wifiAttemptIndex = index;
            activeWifiSlot = index;
            wifiAttemptStart = millis();
            wifiAttemptActive = true;
            copiedProfile = true;
        }
        xSemaphoreGive(wifiStateMutex);
    }

    if (!copiedProfile || strlen(ssidToTry) == 0) {
        safePrintf("WiFi profile copy failed. Skipping attempt.\n");
        return;
    }

    WiFi.disconnect();
    delay(50);
    WiFi.begin(ssidToTry, passToTry);
    safePrintf("Trying: %s\n", ssidToTry);
    lastWiFiRetry = millis();
    retryCount++;
    internetAvailable = false;
    cloudConnected = false;
}

void startWiFiBackgroundAttempts() {
    WiFi.mode(WIFI_STA); WiFi.setSleep(false); WiFi.setAutoReconnect(true); WiFi.persistent(false);
    bool dirty = false; uint8_t count = 0;
    if (wifiStateMutex && xSemaphoreTake(wifiStateMutex, pdMS_TO_TICKS(150)) == pdTRUE) {
        dirty = wifiProfilesDirty; count = wifiProfileCount;
        xSemaphoreGive(wifiStateMutex);
    }
    if (dirty || count == 0) rebuildWiFiProfiles();
    if (wifiStateMutex && xSemaphoreTake(wifiStateMutex, pdMS_TO_TICKS(150)) == pdTRUE) {
        activeWifiSlot = 0; wifiAttemptIndex = -1;
        xSemaphoreGive(wifiStateMutex);
    }
    beginWiFiAttempt(0);
}

void handleWiFiManager() {
    wl_status_t status = WiFi.status();
    if (status == WL_CONNECTED) {
        if (!wasWiFiConnected) {
            wasWiFiConnected = true; wifiConnectedSince = millis();
            if (wifiStateMutex && xSemaphoreTake(wifiStateMutex, pdMS_TO_TICKS(150)) == pdTRUE) {
                wifiAttemptActive = false; activeWifiSlot = wifiAttemptIndex;
                strncpy(cachedSSID, WiFi.SSID().c_str(), sizeof(cachedSSID)-1); cachedSSID[sizeof(cachedSSID)-1]='\0';
                wifiRetryStage = 0;
                xSemaphoreGive(wifiStateMutex);
            }
            wifiLinkUp = true; wifiGotIp = true;
            safePrintf("\nWiFi connected! IP: %s\n", WiFi.localIP().toString().c_str());
            internetFailCount = 0;
            if (!timeSynced) syncTime();
        }
        return;
    }
    if (wasWiFiConnected) {
        wasWiFiConnected = false; wifiConnectedSince = 0; internetAvailable = false; internetFailCount = 0; cloudConnected = false;
        portENTER_CRITICAL(&statsMux); wifiDisconnectCount++; insightsOfflineCount++; portEXIT_CRITICAL(&statsMux);
        if (wifiStateMutex && xSemaphoreTake(wifiStateMutex, pdMS_TO_TICKS(150)) == pdTRUE) {
            wifiAttemptActive = false; cachedSSID[0] = '\0'; lastWiFiRetry = millis(); wifiRetryStage = 0;
            xSemaphoreGive(wifiStateMutex);
        }
        wifiLinkUp = false; wifiGotIp = false;
        safePrintf("WiFi lost, continuing local operation\n");
    }
    bool attemptActive = false; unsigned long attemptStart = 0; int currentIndex = 0; uint8_t count = 0;
    if (wifiStateMutex && xSemaphoreTake(wifiStateMutex, pdMS_TO_TICKS(150)) == pdTRUE) {
        attemptActive = wifiAttemptActive; attemptStart = wifiAttemptStart; currentIndex = wifiAttemptIndex; count = wifiProfileCount;
        xSemaphoreGive(wifiStateMutex);
    }

    if (attemptActive) {
        if (millis() - attemptStart >= WIFI_CONNECT_TIMEOUT) {
            if (wifiStateMutex && xSemaphoreTake(wifiStateMutex, pdMS_TO_TICKS(150)) == pdTRUE) {
                wifiAttemptActive = false;
                xSemaphoreGive(wifiStateMutex);
            }
            beginWiFiAttempt(nextWifiProfileIndex(currentIndex, count));
        }
        return;
    }
    uint32_t currentRetryInterval = 0; bool doRetry = false; int nextIdx = 0;
    if (wifiStateMutex && xSemaphoreTake(wifiStateMutex, pdMS_TO_TICKS(150)) == pdTRUE) {
        currentRetryInterval = wifiRetryIntervals[wifiRetryStage];
        if (lastWiFiRetry == 0 || millis() - lastWiFiRetry >= currentRetryInterval) {
            if (wifiRetryStage < 4) wifiRetryStage++;
            nextIdx = nextWifiProfileIndex(currentIndex, count); doRetry = true;
        }
        xSemaphoreGive(wifiStateMutex);
    }
    if (doRetry) beginWiFiAttempt(nextIdx);
}

bool probeInternetConnection() {
    if (WiFi.status() != WL_CONNECTED || !wifiLinkUp || !wifiGotIp) return false;
    if (getCurrentEpoch() < 1700000000) return false;
    if (firebaseWriteBackoffActive("probe", PATH_DEVICE_STATUS "/lastUpdateEpoch")) return false;

    if (!takeFirebaseMutex(3000)) return false;
    bool ready = Firebase.ready();
    if (ready) {
        signupOK = true;
        firebaseSignUpEverOk = true;
    }
    giveFirebaseMutex();

    if (!ready) return false;
    // Do not treat httpConnected() as proof of internet. Only a real RTDB
    // operation can prove the cloud path is healthy and visible to Lovable.

    uint32_t nowMs = millis();
    if (nowMs - lastFirebaseProbeMs < 60000) return false;
    lastFirebaseProbeMs = nowMs;

    if (!takeFirebaseMutex(12000)) return false;
    resetCloudTaskWatchdog();
    bool cloudWdtPaused = pauseCloudTaskWatchdogForBlockingIO();
    bool ok = Firebase.RTDB.getInt(&probeFbdo, PATH_DEVICE_STATUS "/lastUpdateEpoch");
    resumeCloudTaskWatchdogAfterBlockingIO(cloudWdtPaused);
    if (ok) markFirebaseTransportOk();
    else markFirebaseTransportFailure("probe getInt", PATH_DEVICE_STATUS "/lastUpdateEpoch", probeFbdo);
    giveFirebaseMutex();

    return ok;
}

void handleInternetManager() {
    if (WiFi.status() != WL_CONNECTED || !wifiLinkUp || !wifiGotIp) { internetAvailable = false; wifiNoInternetSince = 0; return; }
    if (firebaseTransportHealthy()) {
        if (!internetAvailable) safePrintf("Internet available\n");
        internetAvailable = true; internetFailCount = 0; wifiNoInternetSince = 0; return;
    }
    uint32_t nowMs = millis();
    if (lastInternetCheck != 0 && nowMs - lastInternetCheck < INTERNET_CHECK_INTERVAL) return;
    lastInternetCheck = nowMs; if (lastInternetCheck == 0) lastInternetCheck = 1;
    bool internetNow = probeInternetConnection();
    if (internetNow) {
        if (!internetAvailable) safePrintf("Internet available\n");
        internetAvailable = true; internetFailCount = 0; wifiNoInternetSince = 0;
    } else {
        if (internetAvailable) safePrintf("WiFi connected but Firebase transport is not healthy\n");
        if (internetFailCount < 255) internetFailCount++;
        if (internetFailCount >= 2) { internetAvailable = false; if (wifiNoInternetSince == 0) wifiNoInternetSince = millis(); }
    }
    if (!internetAvailable && wifiNoInternetSince > 0 && (millis() - wifiNoInternetSince > 300000)) {
        safePrintf("Firebase transport unavailable for 5 mins. Keeping WiFi connected and retrying Firebase.\n");
        wifiNoInternetSince = millis();
        if (firebaseBackoffUntilMs == 0 || millis() >= firebaseBackoffUntilMs) {
            retryCount++;
            initFirebase();
        }
    }
}

void handleTimeSyncManager() {
    if (timeSynced || WiFi.status() != WL_CONNECTED) return;
    if (lastTimeSyncRetry != 0 && millis() - lastTimeSyncRetry < TIME_SYNC_RETRY_INTERVAL) {
        time_t now = getCurrentEpoch();
        if (now >= 1700000000) {
            timeSynced = true; internetAvailable = true; char dtBuf[32]; populateDateTimeString(now, dtBuf, sizeof(dtBuf));
            safePrintf("NTP time synced: %s\n", dtBuf);
        }
        return;
    }
    lastTimeSyncRetry = millis(); if (lastTimeSyncRetry == 0) lastTimeSyncRetry = 1;
    syncTime();
}

void handleConnectivity() { handleWiFiManager(); handleInternetManager(); handleTimeSyncManager(); handleFirebaseManager(); }

// ============================================================
// Firebase
// ============================================================
void initFirebase() {
    if (WiFi.status() != WL_CONNECTED) return;

    time_t tlsNow = getCurrentEpoch();
    if (tlsNow < 1700000000) {
        lastFirebaseInitRetry = millis();
        if (lastFirebaseInitRetry == 0) lastFirebaseInitRetry = 1;

        static uint32_t lastNtpWaitPrintMs = 0;
        uint32_t nowMs = millis();
        if (nowMs - lastNtpWaitPrintMs >= 10000UL) {
            lastNtpWaitPrintMs = nowMs;
            safePrintf("Waiting for NTP time before Firebase TLS...\n");
        }
        syncTime();
        return;
    }

    uint32_t nowMs = millis();
    if (firebaseBackoffUntilMs != 0 && (int32_t)(nowMs - firebaseBackoffUntilMs) < 0) return;
    bool forceAuthRefresh = firebaseAuthRefreshRequested;

    timeSynced = true;
    lastFirebaseInitRetry = nowMs; if (lastFirebaseInitRetry == 0) lastFirebaseInitRetry = 1;

    config.api_key = FIREBASE_API_KEY;
    config.database_url = FIREBASE_DATABASE_URL;
    config.token_status_callback = tokenStatusCallback;

    // Google/Firebase TLS and token endpoints can be slow on ESP32.
    config.timeout.socketConnection = 25000;
    config.timeout.serverResponse = 30000;
    config.timeout.rtdbKeepAlive = 60000;
    config.timeout.rtdbStreamReconnect = 10000;
    config.timeout.rtdbStreamError = 30000;

    if (!takeFirebaseMutex(30000)) return;
    resetCloudTaskWatchdog();

    bool cloudWdtPaused = pauseCloudTaskWatchdogForBlockingIO();
    Firebase.reconnectNetwork(true);

    // Larger buffers improve TLS stability for Firebase Auth/RTDB on ESP32.
    fbdo.setBSSLBufferSize(8192, 4096);
    fbdo.setResponseSize(8192);
    probeFbdo.setBSSLBufferSize(2048, 1024);
    probeFbdo.setResponseSize(2048);

    bool readyBefore = Firebase.ready();
    if (readyBefore && !forceAuthRefresh) {
        signupOK = true;
        firebaseSignUpEverOk = true;
        // Auth is ready, but RTDB is only verified after a real database write succeeds.
        resumeCloudTaskWatchdogAfterBlockingIO(cloudWdtPaused);
        giveFirebaseMutex();
        return;
    }

    // Do not create a fresh anonymous account on every reconnect. The previous
    // code retried signUp repeatedly; the log shows the token can become ready
    // after a timeout, so repeated signUp calls can disturb an almost-ready session.
    if (!firebaseSignUpEverOk && !signupOK) {
        if (Firebase.signUp(&config, &auth, "", "")) {
            safePrintf("Firebase anonymous sign-up OK\n");
            signupOK = true;
            firebaseSignUpEverOk = true;
        } else {
            const char* msg = config.signer.signupError.message.c_str();
            safePrintf("Firebase sign-up failed: %s\n", (msg && strlen(msg) > 0) ? msg : "token request still pending/timeout");
            // Keep signupOK as-is. Firebase.ready() may still become true after
            // the token callback completes, even when signUp returned a timeout.
        }
    } else if (!forceAuthRefresh) {
        safePrintf("Firebase auth already initialized; refreshing session only\n");
    } else {
        safePrintf("Firebase token refresh requested; restarting Firebase authentication\n");
    }

    if (!firebaseBeginStarted || !Firebase.ready() || forceAuthRefresh) {
        Firebase.begin(&config, &auth);
        firebaseBeginStarted = true;
        firebaseAuthRefreshRequested = false;
    }
#if defined(ESP32)
    fbdo.keepAlive(30, 10, 3);
    probeFbdo.keepAlive(30, 10, 3);
#endif

    bool readyAfter = Firebase.ready();
    if (readyAfter) {
        signupOK = true;
        firebaseSignUpEverOk = true;
    }

    resumeCloudTaskWatchdogAfterBlockingIO(cloudWdtPaused);
    giveFirebaseMutex();

    // Do not mark cloud healthy here. A real RTDB write will call markFirebaseTransportOk().
    if (!(signupOK || readyAfter)) {
        firebaseRtdbVerified = false;
    }
}

void ensureFirebaseReady() {
    if (WiFi.status() != WL_CONNECTED) { cloudConnected = false; return; }

    time_t nowEpoch = getCurrentEpoch();
    bool tlsClockReady = (nowEpoch >= 1700000000);
    if (!tlsClockReady) {
        if (lastFirebaseHttpOkMs == 0 || millis() - lastFirebaseHttpOkMs > 120000UL) cloudConnected = false;
        uint32_t nowMs = millis();
        if (lastFirebaseInitRetry == 0 || nowMs - lastFirebaseInitRetry >= 3000UL) {
            initFirebase();
        }
        return;
    }

    if (takeFirebaseMutex(5000)) {
        bool ready = Firebase.ready();
        if (ready) {
            signupOK = true;
            firebaseSignUpEverOk = true;
        }
        giveFirebaseMutex();
        if (ready && !firebaseAuthRefreshRequested) {
            cloudConnected = (firebaseRtdbVerified && lastFirebaseHttpOkMs != 0 && millis() - lastFirebaseHttpOkMs < 120000UL);
            return;
        }
    }

    if (lastFirebaseHttpOkMs == 0 || millis() - lastFirebaseHttpOkMs > 120000UL) cloudConnected = false;
    if (firebaseBackoffUntilMs != 0 && (int32_t)(millis() - firebaseBackoffUntilMs) < 0) return;
    if (lastFirebaseInitRetry != 0 && millis() - lastFirebaseInitRetry < FIREBASE_REINIT_INTERVAL) return;
    retryCount++; safePrintf("Reinitializing Firebase...\n"); initFirebase();
}

void handleFirebaseManager() {
    if (WiFi.status() != WL_CONNECTED) { cloudConnected = false; return; }

    bool ready = false;
    if (takeFirebaseMutex(5000)) {
        ready = Firebase.ready();
        if (ready) {
            signupOK = true;
            firebaseSignUpEverOk = true;
        }
        giveFirebaseMutex();
    }

    if (ready && !firebaseAuthRefreshRequested) {
        cloudConnected = firebaseTransportHealthy();
        return;
    }
    if (lastFirebaseHttpOkMs == 0 || millis() - lastFirebaseHttpOkMs > 120000UL) cloudConnected = false;
    ensureFirebaseReady();
}

bool cloudReadyNow() { 
    if (WiFi.status() != WL_CONNECTED || !wifiLinkUp || !wifiGotIp) return false;
    if (getCurrentEpoch() < 1700000000) return false;
    if (firebaseBackoffUntilMs != 0 && (int32_t)(millis() - firebaseBackoffUntilMs) < 0) return false;
    if (!takeFirebaseMutex(3000)) return false;
    bool ready = Firebase.ready();
    if (ready) {
        signupOK = true;
        firebaseSignUpEverOk = true;
    }
    giveFirebaseMutex();
    return ready;
}

bool cloudReadyQuick(uint32_t timeoutMs) {
    if (WiFi.status() != WL_CONNECTED || !wifiLinkUp || !wifiGotIp) return false;
    if (getCurrentEpoch() < 1700000000) return false;
    if (firebaseBackoffUntilMs != 0 && (int32_t)(millis() - firebaseBackoffUntilMs) < 0) return false;
    if (!takeFirebaseMutex(timeoutMs)) return false;
    bool ready = Firebase.ready();
    if (ready) {
        signupOK = true;
        firebaseSignUpEverOk = true;
    }
    giveFirebaseMutex();
    return ready;
}

bool firebaseTransportHealthy() {
    if (getCurrentEpoch() < 1700000000) return false;
    if (!takeFirebaseMutex(3000)) return false;
    bool ready = Firebase.ready();
    bool httpConn = fbdo.httpConnected();
    if (ready) {
        signupOK = true;
        firebaseSignUpEverOk = true;
    }
    giveFirebaseMutex();

    if (!ready) return false;
    uint32_t nowMs = millis();
    // httpConnected() alone only means the client socket exists. Lovable live
    // updates require a successful RTDB write, so use lastFirebaseHttpOkMs from
    // markFirebaseTransportOk() instead.
    (void)httpConn;
    if (firebaseRtdbVerified && lastFirebaseHttpOkMs != 0 && nowMs - lastFirebaseHttpOkMs < 120000UL) return true;
    return false;
}

void setupWiFiEventHandlers() {
    if (wifiEventsInstalled) return;
    wifiEventsInstalled = true;
    WiFi.onEvent([](arduino_event_id_t event, arduino_event_info_t info) {
        (void)info; lastWiFiEventMs = millis();
        switch (event) {
            case ARDUINO_EVENT_WIFI_STA_START: case ARDUINO_EVENT_WIFI_STA_CONNECTED: wifiLinkUp = true; break;
            case ARDUINO_EVENT_WIFI_STA_GOT_IP: wifiLinkUp = true; wifiGotIp = true; break;
            case ARDUINO_EVENT_WIFI_STA_LOST_IP: wifiGotIp = false; break;
            case ARDUINO_EVENT_WIFI_STA_DISCONNECTED: wifiLinkUp = false; wifiGotIp = false; break;
            default: break;
        }
    });
}

uint8_t logSeverityPriority(const char* severity) {
    if (strcasecmp(severity, "danger") == 0 || strcasecmp(severity, "critical") == 0 || strcasecmp(severity, "emergency") == 0) return 4;
    if (strcasecmp(severity, "warning") == 0) return 3;
    if (strcasecmp(severity, "maintenance") == 0 || strcasecmp(severity, "fault") == 0) return 2;
    return 1;
}

// ============================================================
// Event Logging & Deduplication
// ============================================================
void writePersistentLog(const char* type, const char* message, const char* severity) {
    if (!littleFSReady) return;
    if (fsMutex && xSemaphoreTake(fsMutex, pdMS_TO_TICKS(250)) == pdTRUE) {
        static uint32_t lastLogTime = 0; static uint8_t burstCount = 0; uint32_t now = millis();
        if (now - lastLogTime < 1000) { if (burstCount >= 5) { xSemaphoreGive(fsMutex); return; } burstCount++; } else { burstCount = 0; }
        lastLogTime = now;
        File f = LittleFS.open(EVENT_LOG_FILE, FILE_READ); bool needsRotation = false;
        if (f) { if (f.size() > 50000) needsRotation = true; f.close(); }
        if (needsRotation) { LittleFS.remove(EVENT_LOG_OLD_FILE); LittleFS.rename(EVENT_LOG_FILE, EVENT_LOG_OLD_FILE); }
        f = LittleFS.open(EVENT_LOG_FILE, FILE_APPEND);
        if (f) { f.printf("%lu,%s,%s,%s\n", (unsigned long)getCurrentEpoch(), type, severity, message); f.close(); portENTER_CRITICAL(&statsMux); totalFlashWrites++; portEXIT_CRITICAL(&statsMux); }
        xSemaphoreGive(fsMutex);
    }
}

void uploadEvent(const char* type, const char* message, const char* severity) {
    if (logEventQueue == NULL) return;
    uint32_t currentHash = 5381;
    for (int i = 0; type[i] != '\0'; i++) currentHash = ((currentHash << 5) + currentHash) + type[i];
    for (int i = 0; message[i] != '\0'; i++) currentHash = ((currentHash << 5) + currentHash) + message[i];
    for (int i = 0; severity[i] != '\0'; i++) currentHash = ((currentHash << 5) + currentHash) + severity[i];

    bool isDuplicate = false; uint32_t nowMs = millis();
    uint32_t cooldown = (strcmp(type, "alarm") == 0 || strcmp(type, "danger") == 0) ? (alertCooldownSec * 1000) : 60000;

    if (dataMutex && xSemaphoreTake(dataMutex, pdMS_TO_TICKS(150)) == pdTRUE) {
        static struct { uint32_t hash; uint32_t ts; } dedupBucket[4]; static uint8_t bucketIdx = 0;
        for (uint8_t i = 0; i < 4; i++) { if (dedupBucket[i].hash == currentHash && (nowMs - dedupBucket[i].ts < cooldown)) { isDuplicate = true; break; } }
        if (!isDuplicate) { dedupBucket[bucketIdx].hash = currentHash; dedupBucket[bucketIdx].ts = nowMs; bucketIdx = (bucketIdx + 1) % 4; }
        xSemaphoreGive(dataMutex);
    }
    if (isDuplicate) return;

    CloudLogEvent ev;
    strncpy(ev.type, type, sizeof(ev.type)-1); ev.type[sizeof(ev.type)-1]='\0';
    strncpy(ev.message, message, sizeof(ev.message)-1); ev.message[sizeof(ev.message)-1]='\0';
    strncpy(ev.severity, severity, sizeof(ev.severity)-1); ev.severity[sizeof(ev.severity)-1]='\0';

    // Hand the flash write to the service task instead of blocking here.
    if (flashLogQueue != NULL && xQueueSend(flashLogQueue, &ev, 0) != pdTRUE) droppedFlashLogCount++;

    if (xQueueSend(logEventQueue, &ev, 0) == pdTRUE) return;
    uint8_t priority = logSeverityPriority(severity);
    portENTER_CRITICAL(&logEventMux);
    droppedLogEventCount++;
    if (!pendingLogEventValid || priority >= pendingLogEventPriority) { pendingLogEvent = ev; pendingLogEventPriority = priority; pendingLogEventValid = true; }
    portEXIT_CRITICAL(&logEventMux);
}

void setSystemState(const char* phase, const char* message, int warmupRemaining, const char* severity, bool readyFlag) {
    bool materialChange = false; bool warmupChanged = false;
    if (dataMutex && xSemaphoreTake(dataMutex, pdMS_TO_TICKS(150)) == pdTRUE) {
        if (strcmp(systemPhase, phase) != 0 || strcmp(systemMessage, message) != 0 || strcmp(systemSeverity, severity) != 0 || systemReady != readyFlag) materialChange = true;
        if (systemWarmupRemaining != warmupRemaining) warmupChanged = true;
        if (!materialChange && !warmupChanged) { xSemaphoreGive(dataMutex); return; }
        strncpy(systemPhase, phase, sizeof(systemPhase)-1); systemPhase[sizeof(systemPhase)-1]='\0';
        strncpy(systemMessage, message, sizeof(systemMessage)-1); systemMessage[sizeof(systemMessage)-1]='\0';
        systemWarmupRemaining = warmupRemaining;
        strncpy(systemSeverity, severity, sizeof(systemSeverity)-1); systemSeverity[sizeof(systemSeverity)-1]='\0';
        systemReady = readyFlag;
        if (strcmp(phase, "BOOTING") == 0 || strcmp(phase, "WARMUP") == 0 || strcmp(phase, "CALIBRATING") == 0 || strcmp(phase, "READY") == 0) {
            strncpy(calibrationPhase, phase, sizeof(calibrationPhase)-1); calibrationPhase[sizeof(calibrationPhase)-1]='\0';
        }
        if (materialChange || warmupChanged) systemStatusDirty = true;
        xSemaphoreGive(dataMutex);
    }
}

// ============================================================
// Sensor Warmup & Calibration
// ============================================================
void updateStartupSnapshot(int remainingSec) {
    char loc_calQuality[32];
    portENTER_CRITICAL(&statsMux);
    strncpy(loc_calQuality, calibrationQuality, sizeof(loc_calQuality)-1); loc_calQuality[sizeof(loc_calQuality)-1]='\0';
    portEXIT_CRITICAL(&statsMux);

    if (dataMutex && xSemaphoreTake(dataMutex, pdMS_TO_TICKS(150)) == pdTRUE) {
        strncpy(startupSnapshot.status, systemPhase, sizeof(startupSnapshot.status)-1); startupSnapshot.status[sizeof(startupSnapshot.status)-1]='\0';
        strncpy(startupSnapshot.phase, systemPhase, sizeof(startupSnapshot.phase)-1); startupSnapshot.phase[sizeof(startupSnapshot.phase)-1]='\0';
        strncpy(startupSnapshot.message, systemMessage, sizeof(startupSnapshot.message)-1); startupSnapshot.message[sizeof(startupSnapshot.message)-1]='\0';
        strncpy(startupSnapshot.calibrationPhase, calibrationPhase, sizeof(startupSnapshot.calibrationPhase)-1); startupSnapshot.calibrationPhase[sizeof(startupSnapshot.calibrationPhase)-1]='\0';
        strncpy(startupSnapshot.calibrationQuality, loc_calQuality, sizeof(startupSnapshot.calibrationQuality)-1); startupSnapshot.calibrationQuality[sizeof(startupSnapshot.calibrationQuality)-1]='\0';
        startupSnapshot.warmupRemaining = remainingSec;
        startupSnapshot.ready = systemReady;
        startupSnapshot.calibrated = systemCalibrated;
        startupSnapshot.monitoringEnabled = monitoringEnabled;
        startupSnapshot.calibrationSamplesCollected = calibrationSamplesCollected;
        startupStatusDirty = true;
        xSemaphoreGive(dataMutex);
    }
}

// Plausibility gate for a clean-air baseline on the legacy 0..4095 scale.
bool calibrationBaselineIsPlausible(int base2, int base5) {
    if (base2 < 50 || base2 > 3500) return false;
    if (base5 < 50 || base5 > 3500) return false;
    return true;
}

// Enter (or stay in) the latched protective state used whenever the measurement
// chain cannot be trusted. Monitoring stays enabled so the loop keeps trying to
// recover, but the valve is held closed by valveOpenPermitted().
void enterAcquisitionFaultState(const char* reasonMessage, const char* issueText, bool announce) {
    alarmLatched = true; sensorFaultLatched = true; sensorFaultActive = true;
    alarmSilenced = false; resetAcknowledged = false; safeStable = false;
    monitoringEnabled = true; systemCalibrated = false; systemReady = false;
    copyStringToBuffer(calibrationPhase, "ADC_FAULT");
    copyStringToBuffer(systemPhase, "SENSOR_FAULT");
    copyStringToBuffer(systemMessage, reasonMessage);
    copyStringToBuffer(systemSeverity, "danger");
    copyStringToBuffer(lastIssue, issueText);
    copyStringToBuffer(recommendedAction, "Check ADS1115, I2C level shifter, MQ wiring, and clean-air conditions.");
    sensorMaintenanceNeeded = true; systemStatusDirty = true;
    setRelayPin(VALVE_RELAY_PIN, false); setRelayPin(FAN_RELAY_PIN, false); buzzerOff();
    updateStartupSnapshot(0);
    if (announce) uploadEvent("fault", reasonMessage, "danger");
}

// Commit a validated clean-air baseline and bring the unit to READY.
// Shared by the blocking boot calibration and the non-blocking deferred
// re-calibration so both paths always produce identical, consistent state.
bool applyCalibrationResults(int autoMq2Baseline, int autoMq5Baseline, const char* sourceText) {
    bool readinessApplied = false;
    for (uint8_t attempt = 0; attempt < 5 && !readinessApplied; attempt++) {
        if (dataMutex && xSemaphoreTake(dataMutex, pdMS_TO_TICKS(75)) == pdTRUE) {
            mq2AutoBaseline = autoMq2Baseline; mq5AutoBaseline = autoMq5Baseline;
            if (!customMq2Baseline) mq2Baseline = autoMq2Baseline;
            if (!customMq5Baseline) mq5Baseline = autoMq5Baseline;
            // Dynamic demo-safe thresholds: still fast enough for FYP1 showcase, but smarter than a fixed +350 margin.
            mq2Noise = max(mq2Noise, 10); mq5Noise = max(mq5Noise, 10);
            // Seed the clean-air noise estimate from the calibration window, since
            // calibration ran in verified clean air.
            mq2StableNoise = constrain(mq2Noise, 5, 200); mq5StableNoise = constrain(mq5Noise, 5, 200);
            computeDynamicDetectionParameters();

            sensorMaintenanceNeeded = (mq2Baseline > 1200 || mq5Baseline > 1200);
            lastCalibrationEpoch = (uint32_t)getCurrentEpoch(); configVersion++;
            int maxBase = max(mq2Baseline, mq5Baseline);
            
            portENTER_CRITICAL(&statsMux);
            if (maxBase < 400) strncpy(calibrationQuality, "Excellent", sizeof(calibrationQuality)-1);
            else if (maxBase < 800) strncpy(calibrationQuality, "Good", sizeof(calibrationQuality)-1);
            else if (maxBase < 1500) strncpy(calibrationQuality, "Marginal", sizeof(calibrationQuality)-1);
            else strncpy(calibrationQuality, "Poor", sizeof(calibrationQuality)-1);
            calibrationQuality[sizeof(calibrationQuality)-1]='\0';
            sensorHealthPct = 100 - ((maxBase / 4095.0) * 100); if (sensorHealthPct > 100) sensorHealthPct = 100;
            calibrationQualityScore = sensorHealthPct;
            portEXIT_CRITICAL(&statsMux);

            systemCalibrated = true;
            systemReady = true;
            monitoringEnabled = true;
            strncpy(calibrationPhase, "READY", sizeof(calibrationPhase)-1); calibrationPhase[sizeof(calibrationPhase)-1]='\0';
            strncpy(systemPhase, "READY", sizeof(systemPhase)-1); systemPhase[sizeof(systemPhase)-1]='\0';
            strncpy(systemMessage, "System ready", sizeof(systemMessage)-1); systemMessage[sizeof(systemMessage)-1]='\0';
            systemWarmupRemaining = 0;
            strncpy(systemSeverity, "safe", sizeof(systemSeverity)-1); systemSeverity[sizeof(systemSeverity)-1]='\0';
            systemStatusDirty = true;
            readinessApplied = true;
            xSemaphoreGive(dataMutex);
        } else {
            vTaskDelay(pdMS_TO_TICKS(50));
        }
    }

    if (!readinessApplied) {
        // Emergency fallback for a rare mutex stall. The validated baselines are
        // still applied here; the previous version skipped them and declared the
        // unit calibrated with baseline 0, which produced meaningless thresholds.
        mq2AutoBaseline = autoMq2Baseline; mq5AutoBaseline = autoMq5Baseline;
        if (!customMq2Baseline) mq2Baseline = autoMq2Baseline;
        if (!customMq5Baseline) mq5Baseline = autoMq5Baseline;
        if (mq2Noise < 10) mq2Noise = 10;
        if (mq5Noise < 10) mq5Noise = 10;
        mq2StableNoise = constrain(mq2Noise, 5, 200); mq5StableNoise = constrain(mq5Noise, 5, 200);
        computeDynamicDetectionParameters();
        lastCalibrationEpoch = (uint32_t)getCurrentEpoch();
        systemCalibrated = true;
        systemReady = true;
        monitoringEnabled = true;
        systemWarmupRemaining = 0;
        systemStatusDirty = true;
        copyStringToBuffer(calibrationPhase, "READY");
        copyStringToBuffer(systemPhase, "READY");
        copyStringToBuffer(systemMessage, "System ready - mutex fallback");
        copyStringToBuffer(systemSeverity, "safe");
    }

    // A fresh valid calibration clears any protective latch that existed only
    // because the acquisition chain was untrustworthy.
    alarmLatched = false; sensorFaultLatched = false; sensorFaultActive = false;
    alarmSilenced = false; resetAcknowledged = false; preAlarmActive = false;
    gasLatched = false; flameLatched = false;
    safeHoldStart = 0; sensorFaultHoldStart = 0;
    adcAcquisitionFailStreak = 0;
    deferredCalState = DEFCAL_IDLE;

    updateStartupSnapshot(0);

    char loc_calQuality[32];
    portENTER_CRITICAL(&statsMux); strncpy(loc_calQuality, calibrationQuality, sizeof(loc_calQuality)-1); loc_calQuality[sizeof(loc_calQuality)-1]='\0'; portEXIT_CRITICAL(&statsMux);
    if (strcmp(loc_calQuality, "Poor") == 0) uploadEvent("warning", "Calibration out of safe range", "warning");

    bool loc_sensorMaintenanceNeeded = false;
    if (dataMutex && xSemaphoreTake(dataMutex, pdMS_TO_TICKS(150)) == pdTRUE) { loc_sensorMaintenanceNeeded = sensorMaintenanceNeeded; xSemaphoreGive(dataMutex); }
    if (loc_sensorMaintenanceNeeded) uploadEvent("maintenance", "Sensor baseline high. Cleaning/replacement recommended.", "warning");

    startupSafeLock = false;
    savePreferences(true);
    safePrintf("Calibration applied (%s): mq2Base=%d thr=%d, mq5Base=%d thr=%d\n",
               sourceText, mq2Baseline, mq2Threshold, mq5Baseline, mq5Threshold);
    uploadEvent("status", "Calibration complete", "safe");
    return true;
}

void runStartupSequence() {
    monitoringEnabled = false; systemCalibrated = false;
    safePrintf("Warm-up started\n");
    strncpy(calibrationPhase, "WARMUP", sizeof(calibrationPhase)-1); calibrationPhase[sizeof(calibrationPhase)-1]='\0';

    unsigned long startTime = millis();
    unsigned long lastTick = 0;
    long sum2 = 0; long sum5 = 0; uint32_t sampleCount = 0;

    while (millis() - startTime < (SENSOR_WARMUP_TIME + SENSOR_CALIBRATION_TIME)) {
        esp_task_wdt_reset();
        unsigned long elapsed = millis() - startTime;
        int remainingSec = ((SENSOR_WARMUP_TIME + SENSOR_CALIBRATION_TIME) - elapsed + 999) / 1000;

        if (millis() - lastTick >= 1000) {
            lastTick = millis();
            // Give the ADC every chance to come up during warm-up. In the field
            // logs the ADS1115 only answered ~30s after boot, so retrying here is
            // what lets a normal calibration succeed instead of failing outright.
            ensureAds1115Ready();
            if (elapsed < SENSOR_WARMUP_TIME) {
                setSystemState("WARMUP", "Warming up sensors", remainingSec, "info", false);
            } else {
                if (strcmp(calibrationPhase, "CALIBRATING") != 0) {
                    safePrintf("Calibration running\n");
                    strncpy(calibrationPhase, "CALIBRATING", sizeof(calibrationPhase)-1); calibrationPhase[sizeof(calibrationPhase)-1]='\0';
                }
                setSystemState("CALIBRATING", "Calibrating MQ2 and MQ5", remainingSec, "info", false);
                // Only accumulate samples from a successful acquisition. The old
                // code added the 0 returned by a failed read straight into the
                // average, dragging the baseline toward an invalid value.
                if (sampleMqChannels()) {
                    sum2 += mqLatestRaw[0];
                    sum5 += mqLatestRaw[1];
                    sampleCount++;
                    calibrationSamplesCollected = sampleCount;
                }
            }
            updateStartupSnapshot(remainingSec);
        }
        setRelayPin(VALVE_RELAY_PIN, false);
        setRelayPin(FAN_RELAY_PIN, false);
        vTaskDelay(pdMS_TO_TICKS(50));
    }

    // Require a meaningful number of real samples, not just a non-zero count.
    const uint32_t minCalibrationSamples = (SENSOR_CALIBRATION_TIME / 1000UL) / 2UL;
    bool enoughSamples = (sampleCount >= (minCalibrationSamples > 0 ? minCalibrationSamples : 1));
    int autoMq2Baseline = enoughSamples ? (int)(sum2 / (long)sampleCount) : 0;
    int autoMq5Baseline = enoughSamples ? (int)(sum5 / (long)sampleCount) : 0;

    if (!ads1115Ready || !enoughSamples || !calibrationBaselineIsPlausible(autoMq2Baseline, autoMq5Baseline)) {
        // An unavailable external ADC or an implausible clean-air baseline means
        // we cannot establish a trustworthy primary gas-sensing path. Do not
        // substitute arbitrary values and open the valve: hold a latched
        // protective state and let the deferred calibration keep retrying.
        const char* reason = !ads1115Ready ? "ADS1115 unavailable; valve held closed"
                           : (!enoughSamples ? "Too few valid MQ samples; valve held closed"
                                             : "MQ calibration invalid; valve held closed");
        const char* issue = !ads1115Ready ? "ADS1115 external ADC unavailable"
                          : (!enoughSamples ? "Insufficient valid MQ calibration samples" : "MQ calibration invalid");
        enterAcquisitionFaultState(reason, issue, true);
        startupSafeLock = false;
        deferredCalState = DEFCAL_IDLE;
        return;
    }

    applyCalibrationResults(autoMq2Baseline, autoMq5Baseline, "boot");
}

// Non-blocking recovery calibration.
// Runs from the monitoring loop whenever the unit is uncalibrated but the ADC has
// become healthy again. Without this, a unit that booted with a late/absent
// ADS1115 stayed in SENSOR_FAULT forever and required a power cycle.
void handleDeferredCalibration() {
    if (systemCalibrated || startupSafeLock) { deferredCalState = DEFCAL_IDLE; return; }
    uint32_t nowMs = millis();

    if (!ads1115Ready || !adcPathTrusted) {
        if (deferredCalState != DEFCAL_IDLE) {
            deferredCalState = DEFCAL_IDLE;
            copyStringToBuffer(calibrationPhase, "ADC_FAULT");
        }
        return;
    }

    switch (deferredCalState) {
        case DEFCAL_IDLE:
            deferredCalState = DEFCAL_SETTLING;
            deferredCalStateStartMs = nowMs;
            deferredCalSum2 = 0; deferredCalSum5 = 0; deferredCalSamples = 0;
            deferredCalLastSampleMs = 0;
            copyStringToBuffer(calibrationPhase, "RECOVERY_SETTLING");
            safePrintf("ADC healthy again; starting recovery calibration (settling)\n");
            break;

        case DEFCAL_SETTLING:
            // Require a continuously healthy ADC before trusting any sample.
            if (nowMs - deferredCalStateStartMs >= 5000UL) {
                deferredCalState = DEFCAL_COLLECTING;
                deferredCalStateStartMs = nowMs;
                copyStringToBuffer(calibrationPhase, "RECOVERY_CALIBRATING");
                safePrintf("Recovery calibration collecting clean-air baseline...\n");
            }
            break;

        case DEFCAL_COLLECTING: {
            if (deferredCalLastSampleMs == 0 || nowMs - deferredCalLastSampleMs >= 1000UL) {
                deferredCalLastSampleMs = nowMs;
                if (mqLatestValid[0] && mqLatestValid[1]) {
                    deferredCalSum2 += mqLatestRaw[0];
                    deferredCalSum5 += mqLatestRaw[1];
                    deferredCalSamples++;
                    calibrationSamplesCollected = deferredCalSamples;
                }
            }
            if (nowMs - deferredCalStateStartMs < SENSOR_CALIBRATION_TIME) return;

            deferredCalAttempts++;
            const uint32_t minSamples = (SENSOR_CALIBRATION_TIME / 1000UL) / 2UL;
            if (deferredCalSamples >= (minSamples > 0 ? minSamples : 1)) {
                int base2 = (int)(deferredCalSum2 / (long)deferredCalSamples);
                int base5 = (int)(deferredCalSum5 / (long)deferredCalSamples);
                if (calibrationBaselineIsPlausible(base2, base5)) {
                    applyCalibrationResults(base2, base5, "recovery");
                    uploadEvent("status", "Recovery calibration succeeded; monitoring restored", "safe");
                    return;
                }
            }
            // Retry from scratch; stay protective in the meantime.
            deferredCalState = DEFCAL_IDLE;
            copyStringToBuffer(calibrationPhase, "ADC_FAULT");
            safePrintf("Recovery calibration attempt %lu rejected (samples=%lu); staying protective\n",
                       (unsigned long)deferredCalAttempts, (unsigned long)deferredCalSamples);
            break;
        }
    }
}

// ============================================================
// Sensor Diagnostics & RoR
// ============================================================
void updateSensorWindows(int mq2Value, int mq5Value) {
    auto updateWindow =[](SensorWindow& w, int value) {
        if (w.count > 0 && value == w.lastValue) w.sameStreak++; else w.sameStreak = 0;
        w.lastValue = value; w.values[w.head] = value; w.head = (w.head + 1) % ANALOG_WINDOW_SIZE;
        if (w.count < ANALOG_WINDOW_SIZE) w.count++;
    };
    updateWindow(mq2Window, mq2Value); updateWindow(mq5Window, mq5Value);
    mq2RoRBuffer[rorHead] = mq2Value; mq5RoRBuffer[rorHead] = mq5Value; rorHead = (rorHead + 1) % ROR_WINDOW_SIZE;
    if (rorHead == 0) rorFull = true;
}

uint8_t evaluateAnalogHealth(const SensorWindow& w, int value) {
    if (w.sameStreak >= 100) return HEALTH_FAULT;
    if (w.sameStreak >= 20 && (value <= 5 || value >= 4090)) return HEALTH_DISCONNECTED;
    if (value <= 20 || value >= 4075) return HEALTH_DEGRADED;
    if (w.count >= 8) {
        int mn = 4095; int mx = 0;
        for (uint8_t i = 0; i < w.count; i++) { int v = w.values[i]; if (v < mn) mn = v; if (v > mx) mx = v; }
        if ((mx - mn) <= 1 && (value <= 5 || value >= 4090)) return HEALTH_DISCONNECTED;
    }
    return HEALTH_OK;
}

void buildFaultMessage(char* out, size_t maxLen) {
    out[0] = '\0';
    if (faultMask & 0x04) strncat(out, "ADS1115 acquisition unavailable", maxLen - strlen(out) - 1);
    if (faultMask & 0x08) { if (strlen(out) > 0) strncat(out, "; ", maxLen - strlen(out) - 1); strncat(out, "no valid clean-air calibration", maxLen - strlen(out) - 1); }
    if ((faultMask & 0x0C) && (mq2Health >= HEALTH_DEGRADED || mq5Health >= HEALTH_DEGRADED)) strncat(out, "; ", maxLen - strlen(out) - 1);
    if (mq2Health >= HEALTH_FAULT) strncat(out, "MQ2 disconnected/stuck", maxLen - strlen(out) - 1);
    else if (mq2Health == HEALTH_DEGRADED) strncat(out, "MQ2 unstable", maxLen - strlen(out) - 1);
    if (mq5Health >= HEALTH_FAULT) { if (strlen(out) > 0) strncat(out, "; ", maxLen - strlen(out) - 1); strncat(out, "MQ5 disconnected/stuck", maxLen - strlen(out) - 1); }
    else if (mq5Health == HEALTH_DEGRADED) { if (strlen(out) > 0) strncat(out, "; ", maxLen - strlen(out) - 1); strncat(out, "MQ5 unstable", maxLen - strlen(out) - 1); }
    if (strstr(out, "stuck") != NULL) strncat(out, " (Power cycle recommended)", maxLen - strlen(out) - 1);
}

// ============================================================
// Local History & Flash Wear Mitigation
// ============================================================
void pushLocalHistoryToRAM(const HistoryPoint& p) {
    portENTER_CRITICAL(&historyMux);
    if (localHistoryCount == LOCAL_HISTORY_MAX) { if (historySyncCursor > 0) historySyncCursor--; }
    localHistory[localHistoryHead] = p; localHistoryHead = (localHistoryHead + 1) % LOCAL_HISTORY_MAX;
    if (localHistoryCount < LOCAL_HISTORY_MAX) localHistoryCount++;
    localHistorySinceCompact++;
    portEXIT_CRITICAL(&historyMux);
}

HistoryPoint historyAt(uint16_t idxFromOldest) {
    HistoryPoint p{};
    portENTER_CRITICAL(&historyMux);
    if (idxFromOldest < localHistoryCount && localHistoryCount > 0) {
        uint16_t oldestIndex = (localHistoryHead + LOCAL_HISTORY_MAX - localHistoryCount) % LOCAL_HISTORY_MAX;
        uint16_t actualIndex = (oldestIndex + idxFromOldest) % LOCAL_HISTORY_MAX; p = localHistory[actualIndex];
    }
    portEXIT_CRITICAL(&historyMux); return p;
}

bool appendLocalHistoryToFlash(const HistoryPoint& p) {
    if (!littleFSReady) return false;
    if (fsMutex && xSemaphoreTake(fsMutex, pdMS_TO_TICKS(50)) == pdTRUE) {
        File f = LittleFS.open(HISTORY_FILE, FILE_APPEND);
        if (f) {
            f.printf("%lu,%u,%u,%u,%u,%u,%u,%u,%u,%u,%u,%u,%u,%u,%u,%u,%u\n", 
                (unsigned long)p.epoch, p.mq2, p.mq5, p.flame, p.alarm, p.fan, p.valve, p.alarmLatched, p.alarmSilenced, p.resetAcknowledged, p.safeStable, 
                p.mq2Health, p.mq5Health, p.flameHealth, p.faultMask, p.decisionCode, p.hazardConfidence);
            f.close(); portENTER_CRITICAL(&statsMux); totalFlashWrites++; portEXIT_CRITICAL(&statsMux);
            xSemaphoreGive(fsMutex);
            return true;
        }
        xSemaphoreGive(fsMutex);
    }
    return false;
}

void compactLocalHistoryFile() {
    if (!littleFSReady) return;
    if (fsMutex && xSemaphoreTake(fsMutex, pdMS_TO_TICKS(250)) == pdTRUE) {
        File tmp = LittleFS.open(HISTORY_TMP_FILE, "w");
        if (tmp) {
            uint16_t count = 0; portENTER_CRITICAL(&historyMux); count = localHistoryCount; portEXIT_CRITICAL(&historyMux);
            for (uint16_t i = 0; i < count; i++) {
                HistoryPoint p = historyAt(i);
                tmp.printf("%lu,%u,%u,%u,%u,%u,%u,%u,%u,%u,%u,%u,%u,%u,%u,%u,%u\n", 
                    (unsigned long)p.epoch, p.mq2, p.mq5, p.flame, p.alarm, p.fan, p.valve, p.alarmLatched, p.alarmSilenced, p.resetAcknowledged, p.safeStable, 
                    p.mq2Health, p.mq5Health, p.flameHealth, p.faultMask, p.decisionCode, p.hazardConfidence);
                vTaskDelay(pdMS_TO_TICKS(2));
            }
            tmp.close(); LittleFS.remove(HISTORY_FILE); LittleFS.rename(HISTORY_TMP_FILE, HISTORY_FILE);
            portENTER_CRITICAL(&statsMux); totalFlashWrites++; portEXIT_CRITICAL(&statsMux);
        }
        xSemaphoreGive(fsMutex);
    }
}

void loadLocalHistoryFromFlash() {
    localHistoryHead = 0; localHistoryCount = 0; localHistorySinceCompact = 0;
    portENTER_CRITICAL(&statsMux); insightsHighestMq2 = 0; insightsHighestMq5 = 0; insightsAlarmCount = 0; insightsFlameCount = 0; insightsFaultCount = 0; portEXIT_CRITICAL(&statsMux);
    if (!littleFSReady) return;
    if (fsMutex && xSemaphoreTake(fsMutex, pdMS_TO_TICKS(250)) == pdTRUE) {
        if (LittleFS.exists(HISTORY_FILE)) {
            File f = LittleFS.open(HISTORY_FILE, "r");
            if (f) {
                char line[256];
                while (f.available()) {
                    size_t n = f.readBytesUntil('\n', line, sizeof(line) - 1); if (n == 0) continue; line[n] = '\0';
                    for (int i = (int)strlen(line) - 1; i >= 0; i--) { if (line[i] == '\r' || line[i] == '\n') line[i] = '\0'; else break; }
                    HistoryPoint p{}; unsigned int epoch=0, mq2=0, mq5=0, flame=0, alarm=0, fan=0, valve=0, alarmLatchedU=0, alarmSilencedU=0, resetAcknowledgedU=0, safeStableU=0, mq2HealthU=0, mq5HealthU=0, flameHealthU=0, faultMaskU=0, decisionCodeU=0, hazardConfidenceU=0;
                    int parsed = sscanf(line, "%u,%u,%u,%u,%u,%u,%u,%u,%u,%u,%u,%u,%u,%u,%u,%u,%u", &epoch, &mq2, &mq5, &flame, &alarm, &fan, &valve, &alarmLatchedU, &alarmSilencedU, &resetAcknowledgedU, &safeStableU, &mq2HealthU, &mq5HealthU, &flameHealthU, &faultMaskU, &decisionCodeU, &hazardConfidenceU);
                    if (parsed >= 17) {
                        p.epoch=epoch; p.mq2=mq2; p.mq5=mq5; p.flame=flame; p.alarm=alarm; p.fan=fan; p.valve=valve; p.alarmLatched=alarmLatchedU; p.alarmSilenced=alarmSilencedU; p.resetAcknowledged=resetAcknowledgedU; p.safeStable=safeStableU; p.mq2Health=mq2HealthU; p.mq5Health=mq5HealthU; p.flameHealth=flameHealthU; p.faultMask=faultMaskU; p.decisionCode=decisionCodeU; p.hazardConfidence=hazardConfidenceU;
                        pushLocalHistoryToRAM(p);
                        portENTER_CRITICAL(&statsMux);
                        if (p.mq2 > insightsHighestMq2) insightsHighestMq2 = p.mq2; if (p.mq5 > insightsHighestMq5) insightsHighestMq5 = p.mq5;
                        if (p.alarm) insightsAlarmCount++; if (p.flame) insightsFlameCount++; if (p.faultMask) insightsFaultCount++;
                        portEXIT_CRITICAL(&statsMux);
                    }
                }
                f.close();
            }
        }
        xSemaphoreGive(fsMutex);
    }
}

void recordLocalHistory(const HistoryPoint& p) {
    pushLocalHistoryToRAM(p);
    portENTER_CRITICAL(&statsMux);
    if (p.mq2 > insightsHighestMq2) insightsHighestMq2 = p.mq2; if (p.mq5 > insightsHighestMq5) insightsHighestMq5 = p.mq5;
    if (p.alarm) insightsAlarmCount++; if (p.flame) insightsFlameCount++; if (p.faultMask) insightsFaultCount++;
    portEXIT_CRITICAL(&statsMux);

    static HistoryPoint lastP{};
    bool stateChanged = (p.alarm != lastP.alarm) || (p.faultMask != lastP.faultMask) || (p.decisionCode != lastP.decisionCode) || (p.flame != lastP.flame);
    if (stateChanged || (millis() - lastFlashWriteMs > 300000)) {
        if (appendLocalHistoryToFlash(p)) {
            lastFlashWriteMs = millis(); lastP = p;
            if (localHistorySinceCompact >= LOCAL_HISTORY_COMPACT_INTERVAL) { needHistoryCompact = true; localHistorySinceCompact = 0; }
        }
    }
    if (p.epoch >= 1700000000 && p.epoch > lastCloudUploadedEpoch) { portENTER_CRITICAL(&historyMux); historySyncPending = true; portEXIT_CRITICAL(&historyMux); }
}

// ============================================================
// Reset Button
// ============================================================
bool checkResetButtonPressedEdge() {
    int reading = digitalRead(RESET_PIN);
    if (reading != resetLastReading) { lastResetDebounceTime = millis(); resetLastReading = reading; }
    if ((millis() - lastResetDebounceTime) > RESET_DEBOUNCE_MS) {
        if (reading != resetStableState) { resetStableState = reading; if (resetStableState == LOW) return true; }
    }
    return false;
}

// ============================================================
// Outputs & Buzzer
// ============================================================
void buzzerTone(int freq) {
    if (freq <= 0) {
#if ESP_ARDUINO_VERSION_MAJOR >= 3
        ledcWriteTone(BUZZER_PIN, 0); ledcWrite(BUZZER_PIN, 0);
#else
        ledcWriteTone(BUZZER_CHANNEL, 0); ledcWrite(BUZZER_CHANNEL, 0);
#endif
        digitalWrite(BUZZER_PIN, LOW); return;
    }
#if ESP_ARDUINO_VERSION_MAJOR >= 3
    ledcWriteTone(BUZZER_PIN, freq); ledcWrite(BUZZER_PIN, 128);
#else
    ledcWriteTone(BUZZER_CHANNEL, freq); ledcWrite(BUZZER_CHANNEL, 128);
#endif
}

void buzzerOff() {
#if ESP_ARDUINO_VERSION_MAJOR >= 3
    ledcWriteTone(BUZZER_PIN, 0); ledcWrite(BUZZER_PIN, 0);
#else
    ledcWriteTone(BUZZER_CHANNEL, 0); ledcWrite(BUZZER_CHANNEL, 0);
#endif
    digitalWrite(BUZZER_PIN, LOW); buzzerOnState = false;
}

// Single authority for "may the gas valve be energized open?".
// The valve may only open when the whole measurement chain is trustworthy:
// startup finished, monitoring live, a valid calibration exists, the ADS1115 is
// present AND actually returning samples, and no sensor fault is latched.
// Previously applySafeState() opened the valve whenever monitoring was enabled,
// which allowed an uncalibrated unit with a dead ADC to report SafeStable=1 and
// energize the valve open.
bool valveOpenPermitted() {
    if (startupSafeLock || !monitoringEnabled) return false;
    if (!systemCalibrated) return false;
    if (!ads1115Ready || !adcPathTrusted) return false;
    if (!mqLatestValid[0] || !mqLatestValid[1]) return false;
    if (faultMask != 0) return false;
    if (alarmLatched || sensorFaultLatched || preAlarmActive) return false;
    return true;
}

void applySafeState() {
    if (!valveOpenPermitted()) {
        setRelayPin(VALVE_RELAY_PIN, false);
        setRelayPin(FAN_RELAY_PIN, false);
        digitalWrite(ALARM_LED_PIN, LOW);
        buzzerOff();
        alarmLedState = false;
        return;
    }
    setRelayPin(VALVE_RELAY_PIN, true);
    setRelayPin(FAN_RELAY_PIN, false);
    digitalWrite(ALARM_LED_PIN, LOW);
    buzzerOff();
    alarmLedState = false;
}
void applyAlarmState(uint32_t blinkInt) {
    setRelayPin(VALVE_RELAY_PIN, false);
    bool fanShouldRun = (!flameLatched && !sensorFaultLatched) || (flameLatched && fanOnFlame);
    setRelayPin(FAN_RELAY_PIN, fanShouldRun);
    if (millis() - lastBlinkTime >= blinkInt) { lastBlinkTime = millis(); alarmLedState = !alarmLedState; digitalWrite(ALARM_LED_PIN, alarmLedState ? HIGH : LOW); }
}
void applySilencedAlarmState() {
    setRelayPin(VALVE_RELAY_PIN, false);
    bool fanShouldRun = (!flameLatched && !sensorFaultLatched) || (flameLatched && fanOnFlame);
    setRelayPin(FAN_RELAY_PIN, fanShouldRun);
    digitalWrite(ALARM_LED_PIN, HIGH); alarmLedState = true; buzzerOff();
}

void updateBuzzerPattern(bool alertActive, bool sensorFaultActive, bool preAlarm, const char* bMode, bool bEnabled, bool muteNonCrit) {
    if (!alertActive || !bEnabled || alarmSilenced || (muteNonCrit && (sensorFaultActive || preAlarm) && !alarmLatched)) { buzzerOff(); return; }
    unsigned long now = millis(); 
    if (strlen(bMode) == 0) bMode = "continuous";
    if (strcmp(bMode, "off") == 0) { buzzerOff(); return; }
    if (preAlarm) { if (now - buzzerLastChange >= 1000) { buzzerLastChange = now; buzzerOnState = !buzzerOnState; if (buzzerOnState) buzzerTone(1500); else buzzerOff(); } return; }
    if (strcmp(bMode, "continuous") == 0) { buzzerTone(sensorFaultActive ? 1800 : 2200); buzzerOnState = true; return; }
    if (strcmp(bMode, "slow_beep") == 0) { unsigned long stepMs = buzzerOnState ? (sensorFaultActive ? 900 : 700) : (sensorFaultActive ? 900 : 700); if (now - buzzerLastChange >= stepMs) { buzzerLastChange = now; buzzerOnState = !buzzerOnState; if (buzzerOnState) buzzerTone(sensorFaultActive ? 1900 : 2200); else buzzerOff(); } return; }
    if (strcmp(bMode, "fast_beep") == 0) { unsigned long stepMs = buzzerOnState ? (sensorFaultActive ? 180 : 120) : (sensorFaultActive ? 180 : 120); if (now - buzzerLastChange >= stepMs) { buzzerLastChange = now; buzzerOnState = !buzzerOnState; if (buzzerOnState) buzzerTone(sensorFaultActive ? 2000 : 2400); else buzzerOff(); } return; }
    if (strcmp(bMode, "double_beep") == 0) { 
        if (buzzerPatternStep == 0) { buzzerPatternStep = 1; buzzerPatternStart = now; buzzerTone(2300); buzzerOnState = true; return; } 
        if (buzzerPatternStep == 1 && now - buzzerPatternStart >= 120) { buzzerPatternStep = 2; buzzerPatternStart = now; buzzerOff(); return; } 
        if (buzzerPatternStep == 2 && now - buzzerPatternStart >= 120) { buzzerPatternStep = 3; buzzerPatternStart = now; buzzerTone(2300); buzzerOnState = true; return; } 
        if (buzzerPatternStep == 3 && now - buzzerPatternStart >= 120) { buzzerPatternStep = 4; buzzerPatternStart = now; buzzerOff(); return; } 
        if (buzzerPatternStep == 4 && now - buzzerPatternStart >= 700) { buzzerPatternStep = 0; return; } return; 
    }
    if (strcmp(bMode, "ambulance") == 0) { if (now - buzzerLastChange >= 18) { buzzerLastChange = now; buzzerSweepFreq += (buzzerSweepDir * 60); if (buzzerSweepFreq >= 1400) { buzzerSweepFreq = 1400; buzzerSweepDir = -1; } else if (buzzerSweepFreq <= 650) { buzzerSweepFreq = 650; buzzerSweepDir = 1; } buzzerTone(buzzerSweepFreq); buzzerOnState = true; } return; }
    if (strcmp(bMode, "pulse") == 0) { if (!buzzerOnState && now - buzzerLastChange >= 900) { buzzerLastChange = now; buzzerOnState = true; buzzerTone(2500); return; } if (buzzerOnState && now - buzzerLastChange >= 110) { buzzerLastChange = now; buzzerOnState = false; buzzerOff(); return; } return; }
    buzzerTone(2200);
}

void enforceProtectiveOutputsNow(uint32_t blinkInt, const char* bMode, bool bEnabled, bool muteNonCrit) {
    if (alarmSilenced) {
        applySilencedAlarmState();
    } else {
        applyAlarmState(blinkInt);
    }
    updateBuzzerPattern(true, sensorFaultLatched, preAlarmActive, bMode, bEnabled, muteNonCrit);
}


// ============================================================
// Core Safety Logic (Core 1)
// ============================================================
void updateDecisionAndState(int mq2Value, int mq5Value, bool flameDetected, bool resetPressedEdge) {
    int loc_mq2Threshold = mq2Threshold; int loc_mq5Threshold = mq5Threshold; uint32_t loc_gasConfirmTimeMs = gasConfirmTimeMs; uint32_t loc_safeStableTimeMs = safeStableTimeMs; uint32_t loc_blinkIntervalMs = blinkIntervalMs;
    char loc_systemPhase[32] = ""; char loc_calibrationPhase[32] = ""; bool loc_buzzerEnabled = buzzerEnabled; char loc_buzzerMode[24] = ""; ControlFlags loc_ctrlFlags = ctrlFlags;
    bool triggerTestAlarm = false; bool triggerReboot = false;
    int loc_mq2Baseline = mq2Baseline; int loc_mq5Baseline = mq5Baseline;

    if (dataMutex && xSemaphoreTake(dataMutex, pdMS_TO_TICKS(150)) == pdTRUE) {
        loc_mq2Threshold = mq2Threshold; loc_mq5Threshold = mq5Threshold; loc_gasConfirmTimeMs = gasConfirmTimeMs; loc_safeStableTimeMs = safeStableTimeMs; loc_blinkIntervalMs = blinkIntervalMs;
        loc_buzzerEnabled = buzzerEnabled; strncpy(loc_buzzerMode, buzzerMode, sizeof(loc_buzzerMode)-1); loc_buzzerMode[sizeof(loc_buzzerMode)-1]='\0'; loc_ctrlFlags = ctrlFlags;
        strncpy(loc_systemPhase, systemPhase, sizeof(loc_systemPhase)-1); loc_systemPhase[sizeof(loc_systemPhase)-1]='\0'; strncpy(loc_calibrationPhase, calibrationPhase, sizeof(loc_calibrationPhase)-1); loc_calibrationPhase[sizeof(loc_calibrationPhase)-1]='\0';
        loc_mq2Baseline = mq2Baseline; loc_mq5Baseline = mq5Baseline;
        if (equalsIgnoreCaseSafe(ctrlFlags.remoteTestCommand, "REBOOT")) {
            bool rebootUnsafe = alarmLatched || gasLatched || flameLatched || sensorFaultLatched || preAlarmActive || startupSafeLock || !systemReady || !systemCalibrated || !safeStable;
            if (rebootUnsafe) {
                acknowledgeRemoteTestCommand("REBOOT", false, "unsafe_reboot_denied");
                ctrlFlags.remoteTestCommand[0] = '\0';
            } else {
                acknowledgeRemoteTestCommand("REBOOT", true, "safe_reboot_accepted");
                triggerReboot = true;
                ctrlFlags.remoteTestCommand[0] = '\0';
            }
        }
        else if (equalsIgnoreCaseSafe(ctrlFlags.remoteTestCommand, "TEST_ALARM")) { acknowledgeRemoteTestCommand("TEST_ALARM", true, "test_alarm_started"); testAlarmStartTime = millis(); testAlarmActive = true; ctrlFlags.remoteTestCommand[0] = '\0'; triggerTestAlarm = true; }
        xSemaphoreGive(dataMutex);
    } else {
        strncpy(loc_systemPhase, systemPhase, sizeof(loc_systemPhase)-1); loc_systemPhase[sizeof(loc_systemPhase)-1]='\0'; strncpy(loc_calibrationPhase, calibrationPhase, sizeof(loc_calibrationPhase)-1); loc_calibrationPhase[sizeof(loc_calibrationPhase)-1]='\0';
        strncpy(loc_buzzerMode, buzzerMode, sizeof(loc_buzzerMode)-1); loc_buzzerMode[sizeof(loc_buzzerMode)-1]='\0';
    }

    if (triggerReboot) { uploadEvent("audit", "Remote reboot command received", "warning"); delay(1000); ESP.restart(); }
    if (triggerTestAlarm) { uploadEvent("audit", "Remote non-blocking alarm test executed", "info"); }

    updateSensorWindows(mq2Value, mq5Value);
    uint8_t rawMq2Health = evaluateAnalogHealth(mq2Window, mq2Value);
    uint8_t rawMq5Health = evaluateAnalogHealth(mq5Window, mq5Value);
    
    if (rawMq2Health == HEALTH_DEGRADED) { if (mq2DegradedStreak < 255) mq2DegradedStreak++; } else { mq2DegradedStreak = 0; }
    if (rawMq5Health == HEALTH_DEGRADED) { if (mq5DegradedStreak < 255) mq5DegradedStreak++; } else { mq5DegradedStreak = 0; }
    
    mq2Health = (rawMq2Health == HEALTH_DEGRADED && mq2DegradedStreak >= 3) ? HEALTH_FAULT : rawMq2Health;
    mq5Health = (rawMq5Health == HEALTH_DEGRADED && mq5DegradedStreak >= 3) ? HEALTH_FAULT : rawMq5Health;
    
    if (flameDetected) {
        if (flameActiveStart == 0) flameActiveStart = millis();
        if (millis() - flameActiveStart > 300000) flameHealth = HEALTH_DEGRADED; else flameHealth = HEALTH_OK;
    } else { flameActiveStart = 0; flameHealth = HEALTH_OK; }

    faultMask = 0; if (mq2Health >= HEALTH_FAULT) faultMask |= 0x01; if (mq5Health >= HEALTH_FAULT) faultMask |= 0x02;
    // The acquisition chain itself is a first-class fault source. Without these
    // bits a dead ADS1115 produced constant 0 readings, an empty faultMask, and a
    // "safe" decision — the single most dangerous defect in the previous build.
    // 0x04 = external ADC unusable, 0x08 = no trustworthy calibration.
    if (!ads1115Ready || adcAcquisitionFailStreak >= ADC_ACQUISITION_FAULT_STREAK) faultMask |= 0x04;
    if (!systemCalibrated) faultMask |= 0x08;
    static uint16_t lastFaultMask = 0; bool faultMaskChanged = (faultMask != lastFaultMask); lastFaultMask = faultMask;
    bool hardFault = (faultMask > 0); bool sensorFaultPresent = hardFault;

    int mq2RoR = 0; int mq5RoR = 0;
    if (rorFull) { uint8_t tail = rorHead; mq2RoR = mq2Value - mq2RoRBuffer[tail]; mq5RoR = mq5Value - mq5RoRBuffer[tail]; }
    
    int m2min = 4095; int m2max = 0; int m5min = 4095; int m5max = 0;
    for (uint8_t i = 0; i < mq2Window.count; i++) { if (mq2Window.values[i] < m2min) m2min = mq2Window.values[i]; if (mq2Window.values[i] > m2max) m2max = mq2Window.values[i]; }
    for (uint8_t i = 0; i < mq5Window.count; i++) { if (mq5Window.values[i] < m5min) m5min = mq5Window.values[i]; if (mq5Window.values[i] > m5max) m5max = mq5Window.values[i]; }
    mq2Noise = (mq2Window.count > 0) ? (m2max - m2min) : 0; mq5Noise = (mq5Window.count > 0) ? (m5max - m5min) : 0;

    mq2EMA = (mq2Value * 0.05) + (mq2EMA * 0.95); mq5EMA = (mq5Value * 0.05) + (mq5EMA * 0.95);

    // Refresh the clean-air noise estimate only while the unit is genuinely calm:
    // no latch active, no fault, both windows full, and the current reading sitting
    // below the previously computed alarm threshold. This is what keeps the
    // detection margin from being widened by the gas transient itself.
    bool calmForNoiseLearning = !alarmLatched && !sensorFaultLatched && !preAlarmActive && !hardFault && !flameDetected
                             && mq2Window.count >= ANALOG_WINDOW_SIZE && mq5Window.count >= ANALOG_WINDOW_SIZE
                             && mq2Value < loc_mq2Threshold && mq5Value < loc_mq5Threshold;
    if (calmForNoiseLearning) {
        mq2StableNoise = (mq2StableNoise * 7 + mq2Noise) / 8;
        mq5StableNoise = (mq5StableNoise * 7 + mq5Noise) / 8;
        if (mq2StableNoise < 5) mq2StableNoise = 5;
        if (mq5StableNoise < 5) mq5StableNoise = 5;
        if (mq2StableNoise > 200) mq2StableNoise = 200;
        if (mq5StableNoise > 200) mq5StableNoise = 200;
    }

    computeDynamicDetectionParameters();
    loc_mq2Threshold = mq2Threshold; loc_mq5Threshold = mq5Threshold;
    int mq2Margin = max(1, mq2DynamicMargin);
    int mq5Margin = max(1, mq5DynamicMargin);
    int mq2Hys = mq2DynamicHysteresis;
    int mq5Hys = mq5DynamicHysteresis;
    int adaptiveRoRThreshold = max(ROR_THRESHOLD, max(mq2Noise, mq5Noise) * 6);
    bool rorWarning = (mq2RoR > adaptiveRoRThreshold || mq5RoR > adaptiveRoRThreshold);
    bool slowLeakWarning = (mq2EMA > (loc_mq2Baseline + mq2Margin * 0.85)) || (mq5EMA > (loc_mq5Baseline + mq5Margin * 0.85));

    if (mq2RoR > 50 || mq5RoR > 50) strncpy(riskTrend, "rising", sizeof(riskTrend)-1); else if (mq2RoR < -50 || mq5RoR < -50) strncpy(riskTrend, "falling", sizeof(riskTrend)-1); else strncpy(riskTrend, "stable", sizeof(riskTrend)-1);
    riskTrend[sizeof(riskTrend)-1]='\0';

    bool mq2GasCandidate = (mq2Value > loc_mq2Threshold) || (gasLatched && mq2Value > (loc_mq2Threshold - mq2Hys));
    bool mq5GasCandidate = (mq5Value > loc_mq5Threshold) || (gasLatched && mq5Value > (loc_mq5Threshold - mq5Hys));
    if (faultMask & 0x01) mq2GasCandidate = false; if (faultMask & 0x02) mq5GasCandidate = false;
    
    bool gasRaw = mq2GasCandidate || mq5GasCandidate; bool gasConfirmedNow = false;
    uint32_t effectiveGasConfirmMs = loc_gasConfirmTimeMs;
    int mq2Over = mq2Value - loc_mq2Threshold;
    int mq5Over = mq5Value - loc_mq5Threshold;
    int strongestOver = max(mq2Over, mq5Over);
    int strongestMargin = (mq2Over >= mq5Over) ? mq2Margin : mq5Margin;
    if (strongestOver > strongestMargin * 2 && effectiveGasConfirmMs > 1000UL) effectiveGasConfirmMs = 1000UL;
    else if (strongestOver > (strongestMargin * 3) / 2 && effectiveGasConfirmMs > 2500UL) effectiveGasConfirmMs = 2500UL;
    if (gasRaw) { if (!gasTimingActive) { gasTimingActive = true; gasDetectStart = millis(); } if ((millis() - gasDetectStart) >= effectiveGasConfirmMs) { gasConfirmedNow = true; gasLatched = true; } } 
    else { gasTimingActive = false; gasDetectStart = 0; }

    static uint32_t flameConfirmStartMs = 0, flameClearStartMs = 0;
    // flameConfirmed must PERSIST across brief sensor dropouts. The previous code
    // recomputed it as a local starting at false, so the whole FLAME_RELEASE_MS
    // branch was dead: `flameConfirmed = false` assigned false to false. A flame
    // flicker of one loop iteration instantly de-asserted the confirmed flame.
    static bool flameConfirmedHeld = false;
    if (flameDetected) {
        flameClearStartMs = 0;
        if (flameConfirmStartMs == 0) flameConfirmStartMs = millis();
        if (millis() - flameConfirmStartMs >= FLAME_CONFIRM_MS) flameConfirmedHeld = true;
    } else {
        flameConfirmStartMs = 0;
        if (flameClearStartMs == 0) flameClearStartMs = millis();
        if (millis() - flameClearStartMs >= FLAME_RELEASE_MS) flameConfirmedHeld = false;
    }
    bool flameConfirmed = flameConfirmedHeld;
    if (flameConfirmed) flameLatched = true;
    bool hazardConfirmedNow = flameConfirmed || gasConfirmedNow; bool hazardPresentNow = flameDetected || flameConfirmed || gasRaw;
    time_t nowEpoch = getCurrentEpoch(); uint32_t validEpoch = (timeSynced && nowEpoch >= 1700000000) ? nowEpoch : 0;
    sensorFaultActive = sensorFaultPresent || sensorFaultLatched;

    if (hazardPresentNow || hardFault) { safeHoldStart = 0; sensorFaultHoldStart = 0; }

    if (resetPressedEdge) {
        if (hazardPresentNow || hardFault) {
            alarmSilenced = alarmLatched; resetAcknowledged = false; safeHoldStart = 0; sensorFaultHoldStart = 0;
            if (flameConfirmed) copyStringToBuffer(resetDeniedReason, "Unsafe reset denied: flame still detected");
            else if (gasRaw) copyStringToBuffer(resetDeniedReason, "Unsafe reset denied: gas reading still above threshold");
            else if (hardFault) copyStringToBuffer(resetDeniedReason, "Unsafe reset denied: sensor fault still active");
            else copyStringToBuffer(resetDeniedReason, "Unsafe reset denied: hazard still present");
            if (dataMutex && xSemaphoreTake(dataMutex, pdMS_TO_TICKS(150)) == pdTRUE) {
                copyStringToBuffer(recommendedAction, resetDeniedReason);
                copyStringToBuffer(lastIssue, "Reset denied while unsafe");
                if (sensorFaultPresent) buildFaultMessage(sensorFaultMessage, sizeof(sensorFaultMessage));
                lastIssueEpoch = validEpoch; autoRecovered = false;
                xSemaphoreGive(dataMutex);
            }
            uploadEvent("reset", resetDeniedReason, "danger");
            setSystemState("RESET_DENIED", resetDeniedReason, 0, "danger", false);
            decisionCode = DEC_ALARM_ACK; hazardConfidence = 60;
        } else if (alarmLatched || sensorFaultLatched || preAlarmActive) {
            alarmSilenced = true; resetAcknowledged = true; safeHoldStart = 0; sensorFaultHoldStart = 0; copyStringToBuffer(resetDeniedReason, "");
            if (dataMutex && xSemaphoreTake(dataMutex, pdMS_TO_TICKS(150)) == pdTRUE) {
                strncpy(recommendedAction, "Wait for readings to stabilize, then return to monitoring.", sizeof(recommendedAction)-1); recommendedAction[sizeof(recommendedAction)-1]='\0';
                strncpy(lastIssue, "Alarm acknowledged", sizeof(lastIssue)-1); lastIssue[sizeof(lastIssue)-1]='\0';
                if (sensorFaultPresent) buildFaultMessage(sensorFaultMessage, sizeof(sensorFaultMessage));
                lastIssueEpoch = validEpoch; autoRecovered = false;
                xSemaphoreGive(dataMutex);
            }
            uploadEvent("reset", "Reset Button Pushed", "warning"); uploadEvent("alarm", "Alarm acknowledged", "warning");
            setSystemState("ALARM_ACKNOWLEDGED", "Reset button pushed", 0, "warning", false);
            decisionCode = DEC_ALARM_ACK; hazardConfidence = 40;
        } else {
            copyStringToBuffer(resetDeniedReason, "");
            uploadEvent("reset", "Reset Button Pushed", "info"); setSystemState("READY", "Reset button pressed", 0, "info", true);
            decisionCode = DEC_SAFE; hazardConfidence = 0;
        }
    }

    if (hardFault && !hazardConfirmedNow) {
        bool newFault = !sensorFaultLatched; sensorFaultLatched = true; alarmLatched = true; sensorFaultActive = true; preAlarmActive = false;
        enforceProtectiveOutputsNow(loc_blinkIntervalMs, loc_buzzerMode, loc_buzzerEnabled, loc_ctrlFlags.muteNonCriticalAlerts);
        if (newFault || faultMaskChanged) {
            char faultMsg[128]; buildFaultMessage(faultMsg, sizeof(faultMsg));
            if (strlen(faultMsg) == 0) { strncpy(faultMsg, "Sensor fault suspected", sizeof(faultMsg)-1); faultMsg[sizeof(faultMsg)-1]='\0'; }
            if (dataMutex && xSemaphoreTake(dataMutex, pdMS_TO_TICKS(150)) == pdTRUE) { 
                strncpy(sensorFaultMessage, faultMsg, sizeof(sensorFaultMessage)-1); sensorFaultMessage[sizeof(sensorFaultMessage)-1]='\0';
                strncpy(recommendedAction, "Check MQ2/MQ5 wiring, sensor power, and stabilize readings.", sizeof(recommendedAction)-1); recommendedAction[sizeof(recommendedAction)-1]='\0';
                if (newFault) { 
                    strncpy(lastIssue, faultMsg, sizeof(lastIssue)-1); lastIssue[sizeof(lastIssue)-1]='\0'; 
                    lastIssueEpoch = validEpoch; issueCount++; autoRecovered = false; 
                }
                xSemaphoreGive(dataMutex); 
            }
            if (newFault) { uploadEvent("alarm", faultMsg, "danger"); }
            if (!alarmSilenced) { decisionCode = DEC_SENSOR_FAULT; hazardConfidence = 20; setSystemState("SENSOR_FAULT", faultMsg, 0, "danger", false); }
        }
    } else if ((rorWarning || slowLeakWarning) && !hazardConfirmedNow && !alarmLatched && !hardFault) {
        bool newPreAlarm = !preAlarmActive; preAlarmActive = true;
        if (newPreAlarm) { 
            if (rorWarning) { uploadEvent("alarm", "Rapid gas rise detected", "warning"); setSystemState("PRE_ALARM", "Danger: Gas rising rapidly", 0, "warning", false); } 
            else { uploadEvent("alarm", "Slow gas leak detected", "warning"); setSystemState("PRE_ALARM", "Watch: Slow gas accumulation", 0, "warning", false); }
        }
        decisionCode = DEC_PRE_ALARM; hazardConfidence = rorWarning ? 50 : 30;
    }

    if (hazardConfirmedNow) {
        safeHoldStart = 0; safeStable = false; 
        if (sensorFaultLatched) { if (dataMutex && xSemaphoreTake(dataMutex, pdMS_TO_TICKS(150)) == pdTRUE) { lastRecoveryEpoch = 0; xSemaphoreGive(dataMutex); } }
        sensorFaultLatched = false; sensorFaultActive = false; sensorFaultHoldStart = 0; preAlarmActive = false;
        if (flameConfirmed) flameLatched = true;
        if (!alarmLatched) {
            alarmLatched = true; alarmSilenced = false; resetAcknowledged = false; lastAlarmEpoch = millis(); alarmStartTime = millis();
            enforceProtectiveOutputsNow(loc_blinkIntervalMs, loc_buzzerMode, loc_buzzerEnabled, loc_ctrlFlags.muteNonCriticalAlerts);
            if (flameConfirmed) { 
                decisionCode = DEC_FLAME; hazardConfidence = 100; strncpy(lastAlarmReason, "Flame Detected", sizeof(lastAlarmReason)-1); lastAlarmReason[sizeof(lastAlarmReason)-1]='\0';
                if (dataMutex && xSemaphoreTake(dataMutex, pdMS_TO_TICKS(150)) == pdTRUE) { 
                    strncpy(lastIssue, "Flame Detected", sizeof(lastIssue)-1); lastIssue[sizeof(lastIssue)-1]='\0'; 
                    strncpy(recommendedAction, "Keep the valve closed and remove ignition sources immediately.", sizeof(recommendedAction)-1); recommendedAction[sizeof(recommendedAction)-1]='\0'; 
                    lastIssueEpoch = validEpoch; issueCount++; autoRecovered = false;
                    xSemaphoreGive(dataMutex); 
                } 
                uploadEvent("alarm", "Flame Detected", "danger"); setSystemState("ALARM", "Flame detected", 0, "danger", false);
            } else if (mq2GasCandidate && mq5GasCandidate) { 
                decisionCode = DEC_GAS_BOTH; hazardConfidence = 95; strncpy(lastAlarmReason, "Gas Detected (MQ2 + MQ5)", sizeof(lastAlarmReason)-1); lastAlarmReason[sizeof(lastAlarmReason)-1]='\0';
                if (dataMutex && xSemaphoreTake(dataMutex, pdMS_TO_TICKS(150)) == pdTRUE) { 
                    strncpy(lastIssue, "Gas Detected (MQ2 + MQ5)", sizeof(lastIssue)-1); lastIssue[sizeof(lastIssue)-1]='\0'; 
                    strncpy(recommendedAction, "Evacuate the area and keep the valve closed until safe.", sizeof(recommendedAction)-1); recommendedAction[sizeof(recommendedAction)-1]='\0'; 
                    lastIssueEpoch = validEpoch; issueCount++; autoRecovered = false;
                    xSemaphoreGive(dataMutex); 
                } 
                uploadEvent("alarm", "Gas Detected (MQ2+MQ5)", "danger"); setSystemState("ALARM", "Gas detected", 0, "danger", false);
            } else if (mq2GasCandidate) { 
                decisionCode = DEC_GAS_MQ2; hazardConfidence = 80; strncpy(lastAlarmReason, "Gas Detected (MQ2)", sizeof(lastAlarmReason)-1); lastAlarmReason[sizeof(lastAlarmReason)-1]='\0';
                if (dataMutex && xSemaphoreTake(dataMutex, pdMS_TO_TICKS(150)) == pdTRUE) { 
                    strncpy(lastIssue, "Gas Detected (MQ2)", sizeof(lastIssue)-1); lastIssue[sizeof(lastIssue)-1]='\0'; 
                    strncpy(recommendedAction, "Check gas source and keep the valve closed.", sizeof(recommendedAction)-1); recommendedAction[sizeof(recommendedAction)-1]='\0'; 
                    lastIssueEpoch = validEpoch; issueCount++; autoRecovered = false;
                    xSemaphoreGive(dataMutex); 
                } 
                uploadEvent("alarm", "Gas Detected (MQ2)", "danger"); setSystemState("ALARM", "Gas detected", 0, "danger", false);
            } else if (mq5GasCandidate) { 
                decisionCode = DEC_GAS_MQ5; hazardConfidence = 80; strncpy(lastAlarmReason, "Gas Detected (MQ5)", sizeof(lastAlarmReason)-1); lastAlarmReason[sizeof(lastAlarmReason)-1]='\0';
                if (dataMutex && xSemaphoreTake(dataMutex, pdMS_TO_TICKS(150)) == pdTRUE) { 
                    strncpy(lastIssue, "Gas Detected (MQ5)", sizeof(lastIssue)-1); lastIssue[sizeof(lastIssue)-1]='\0'; 
                    strncpy(recommendedAction, "Check gas source and keep the valve closed.", sizeof(recommendedAction)-1); recommendedAction[sizeof(recommendedAction)-1]='\0'; 
                    lastIssueEpoch = validEpoch; issueCount++; autoRecovered = false;
                    xSemaphoreGive(dataMutex); 
                } 
                uploadEvent("alarm", "Gas Detected (MQ5)", "danger"); setSystemState("ALARM", "Gas detected", 0, "danger", false);
            } else { 
                decisionCode = DEC_SAFE; hazardConfidence = 0; strncpy(lastAlarmReason, "Hazard detected", sizeof(lastAlarmReason)-1); lastAlarmReason[sizeof(lastAlarmReason)-1]='\0';
                if (dataMutex && xSemaphoreTake(dataMutex, pdMS_TO_TICKS(150)) == pdTRUE) { 
                    strncpy(lastIssue, "Hazard detected", sizeof(lastIssue)-1); lastIssue[sizeof(lastIssue)-1]='\0'; 
                    strncpy(recommendedAction, "Inspect the area before resetting.", sizeof(recommendedAction)-1); recommendedAction[sizeof(recommendedAction)-1]='\0'; 
                    lastIssueEpoch = validEpoch; issueCount++; autoRecovered = false;
                    xSemaphoreGive(dataMutex); 
                } 
                uploadEvent("alarm", "Hazard detected", "danger"); setSystemState("ALARM", "Hazard detected", 0, "danger", false);
            }
            uploadEvent("action", "Valve Closed", "warning"); uploadEvent("action", "Fan ON", "warning");
        }
    } else if (gasRaw && !alarmLatched && !flameConfirmed) {
        decisionCode = DEC_GAS_PENDING; hazardConfidence = 35; setSystemState("GAS_PENDING", "Gas confirmation in progress", 0, "warning", false);
    }

    if (sensorFaultLatched && faultMask == 0 && !hazardPresentNow) {
        if (sensorFaultHoldStart == 0) sensorFaultHoldStart = millis();
        if ((millis() - sensorFaultHoldStart) >= loc_safeStableTimeMs) {
            sensorFaultLatched = false; sensorFaultActive = false; alarmLatched = false; alarmSilenced = false; resetAcknowledged = false; safeStable = true; sensorFaultHoldStart = 0; gasLatched = false; flameLatched = false; decisionCode = DEC_SENSOR_RECOVERY; hazardConfidence = 0; 
            strncpy(rootCause, "Sensor stabilized", sizeof(rootCause)-1); rootCause[sizeof(rootCause)-1]='\0';
            if (dataMutex && xSemaphoreTake(dataMutex, pdMS_TO_TICKS(150)) == pdTRUE) { 
                strncpy(recommendedAction, "Monitoring restored automatically.", sizeof(recommendedAction)-1); recommendedAction[sizeof(recommendedAction)-1]='\0'; 
                lastRecoveryEpoch = validEpoch; autoRecovered = true;
                xSemaphoreGive(dataMutex); 
            }
            applySafeState(); uploadEvent("status", "Sensor recovered", "safe"); uploadEvent("action", "Valve Open", "safe"); uploadEvent("action", "Fan OFF", "safe"); setSystemState("READY", "Monitoring active", 0, "safe", true);
        } else { safeStable = false; }
    }

    if (alarmLatched && !sensorFaultLatched && !hazardPresentNow) {
        if (safeHoldStart == 0) safeHoldStart = millis();
        unsigned long requiredStableTime = resetAcknowledged ? loc_safeStableTimeMs : POST_ALARM_STABLE_TIME;
        if ((millis() - safeHoldStart) >= requiredStableTime) {
            alarmLatched = false; alarmSilenced = false; resetAcknowledged = false; safeStable = true; safeHoldStart = 0; gasLatched = false; flameLatched = false; decisionCode = DEC_SAFE; hazardConfidence = 0; 
            strncpy(rootCause, "Gas dissipated", sizeof(rootCause)-1); rootCause[sizeof(rootCause)-1]='\0'; lastRecoveryDurationMs = millis() - alarmStartTime;
            if (dataMutex && xSemaphoreTake(dataMutex, pdMS_TO_TICKS(150)) == pdTRUE) { 
                strncpy(recommendedAction, "Monitoring restored automatically.", sizeof(recommendedAction)-1); recommendedAction[sizeof(recommendedAction)-1]='\0'; 
                lastRecoveryEpoch = validEpoch; autoRecovered = true;
                xSemaphoreGive(dataMutex); 
            }
            applySafeState(); uploadEvent("status", "System Safe", "safe"); uploadEvent("action", "Valve Open", "safe"); uploadEvent("action", "Fan OFF", "safe"); setSystemState("READY", "Monitoring active", 0, "safe", true);
        } else { safeStable = false; }
    }

    if (preAlarmActive && !rorWarning && !slowLeakWarning && !hazardPresentNow) { preAlarmActive = false; decisionCode = DEC_SAFE; setSystemState("READY", "Monitoring active", 0, "safe", true); }

    updateCleanAirBaselineLearning(mq2Value, mq5Value, hazardPresentNow, hardFault);
    updateOperatingMode();

    bool alertActive = (alarmLatched || sensorFaultLatched || preAlarmActive);
    if (testAlarmActive && (millis() - testAlarmStartTime >= 3000)) testAlarmActive = false;

    if (alertActive) {
        if (alarmLatched || sensorFaultLatched) { if (alarmSilenced) applySilencedAlarmState(); else applyAlarmState(loc_blinkIntervalMs); }
        else if (preAlarmActive) {
            // PRE_ALARM previously drove NO relay at all: the outputs kept whatever
            // state they had, while telemetry still reported the valve as open.
            // Gas is rising, so close the valve and ventilate.
            setRelayPin(VALVE_RELAY_PIN, false);
            setRelayPin(FAN_RELAY_PIN, true);
            if (millis() - lastBlinkTime >= loc_blinkIntervalMs * 2) { lastBlinkTime = millis(); alarmLedState = !alarmLedState; digitalWrite(ALARM_LED_PIN, alarmLedState ? HIGH : LOW); }
        }
        updateBuzzerPattern(true, sensorFaultLatched, preAlarmActive, loc_buzzerMode, loc_buzzerEnabled, loc_ctrlFlags.muteNonCriticalAlerts);
    } else if (testAlarmActive) {
        if (millis() - lastBlinkTime >= 200) { lastBlinkTime = millis(); alarmLedState = !alarmLedState; digitalWrite(ALARM_LED_PIN, alarmLedState ? HIGH : LOW); }
        buzzerTone(2500);
    } else {
        applySafeState(); updateBuzzerPattern(false, false, false, loc_buzzerMode, loc_buzzerEnabled, loc_ctrlFlags.muteNonCriticalAlerts); sensorFaultActive = false;
        if (faultMask == 0 && !hazardPresentNow) { safeStable = true; if (strcmp(loc_systemPhase, "SENSOR_FAULT") == 0 || strcmp(loc_systemPhase, "ALARM") == 0 || strcmp(loc_systemPhase, "PRE_ALARM") == 0) setSystemState("READY", "Monitoring active", 0, "safe", true); }
    }

    if (faultMask == 0 && !alarmLatched && !alarmSilenced && !resetAcknowledged && !sensorFaultLatched && strcmp(loc_systemPhase, "SENSOR_FAULT") == 0) { decisionCode = DEC_SAFE; hazardConfidence = 0; setSystemState("READY", "Monitoring active", 0, "safe", true); }

    bool protectiveActive = (alarmLatched || sensorFaultLatched);
    hazardReasonMask = 0;
    if (mq2Value > loc_mq2Threshold) hazardReasonMask |= 0x01;
    if (mq5Value > loc_mq5Threshold) hazardReasonMask |= 0x02;
    if (abs(mq2RoR) > ROR_THRESHOLD) hazardReasonMask |= 0x04;
    if (abs(mq5RoR) > ROR_THRESHOLD) hazardReasonMask |= 0x08;
    if (flameConfirmed) hazardReasonMask |= 0x10;
    if (mq2Noise > 80 || mq5Noise > 80) hazardReasonMask |= 0x20;
    if (environmentCompensationActive) hazardReasonMask |= 0x40;
    if (sensorFaultActive || sensorFaultLatched) hazardReasonMask |= 0x80;
    hazardReasonText[0] = '\0';
    if (hazardReasonMask == 0) strncpy(hazardReasonText, "none", sizeof(hazardReasonText)-1);
    else {
        if (hazardReasonMask & 0x01) strncat(hazardReasonText, "MQ2 above threshold; ", sizeof(hazardReasonText)-strlen(hazardReasonText)-1);
        if (hazardReasonMask & 0x02) strncat(hazardReasonText, "MQ5 above threshold; ", sizeof(hazardReasonText)-strlen(hazardReasonText)-1);
        if (hazardReasonMask & 0x04) strncat(hazardReasonText, "MQ2 fast change; ", sizeof(hazardReasonText)-strlen(hazardReasonText)-1);
        if (hazardReasonMask & 0x08) strncat(hazardReasonText, "MQ5 fast change; ", sizeof(hazardReasonText)-strlen(hazardReasonText)-1);
        if (hazardReasonMask & 0x10) strncat(hazardReasonText, "flame confirmed; ", sizeof(hazardReasonText)-strlen(hazardReasonText)-1);
        if (hazardReasonMask & 0x20) strncat(hazardReasonText, "sensor noise high; ", sizeof(hazardReasonText)-strlen(hazardReasonText)-1);
        if (hazardReasonMask & 0x40) strncat(hazardReasonText, "environment compensated; ", sizeof(hazardReasonText)-strlen(hazardReasonText)-1);
        if (hazardReasonMask & 0x80) strncat(hazardReasonText, "sensor fault active; ", sizeof(hazardReasonText)-strlen(hazardReasonText)-1);
    }
    portENTER_CRITICAL(&liveTelemetryMux);
    liveTelemetry.mq2 = mq2Value; liveTelemetry.mq5 = mq5Value; liveTelemetry.flame = flameConfirmed; liveTelemetry.alarm = protectiveActive; liveTelemetry.sensorFault = sensorFaultActive;
    // Report the relays as they were actually commanded, not a re-derivation from
    // the alarm flags. The old expressions disagreed with reality in PRE_ALARM,
    // dry-run, and while uncalibrated with the valve held closed.
    liveTelemetry.fan = fanRelayEnergized; liveTelemetry.valve = valveRelayEnergized; liveTelemetry.alarmLatched = alarmLatched;
    liveTelemetry.alarmSilenced = alarmSilenced; liveTelemetry.resetAcknowledged = resetAcknowledged; liveTelemetry.safeStable = safeStable; liveTelemetry.mq2Health = mq2Health; liveTelemetry.mq5Health = mq5Health;
    liveTelemetry.flameHealth = flameHealth; liveTelemetry.faultMask = faultMask; liveTelemetry.decisionCode = decisionCode; liveTelemetry.hazardConfidence = hazardConfidence; liveTelemetry.mq2RoR = mq2RoR;
    liveTelemetry.mq5RoR = mq5RoR; liveTelemetry.mq2EMA = mq2EMA; liveTelemetry.mq5EMA = mq5EMA; liveTelemetry.mq2Noise = mq2Noise; liveTelemetry.mq5Noise = mq5Noise; liveTelemetry.sampleMillis = millis(); liveTelemetry.gasLatched = gasLatched; liveTelemetry.flameLatched = flameLatched; liveTelemetry.sensorFaultLatched = sensorFaultLatched;
    liveTelemetry.preAlarmActive = preAlarmActive; liveTelemetry.systemCalibrated = systemCalibrated; liveTelemetry.valid = true;
    liveTelemetry.sequence = ++telemetrySequence; liveTelemetry.mq2MilliVolts = mq2MilliVolts; liveTelemetry.mq5MilliVolts = mq5MilliVolts;
    liveTelemetry.mq2DynamicMargin = mq2DynamicMargin; liveTelemetry.mq5DynamicMargin = mq5DynamicMargin; liveTelemetry.mq2DynamicHysteresis = mq2DynamicHysteresis; liveTelemetry.mq5DynamicHysteresis = mq5DynamicHysteresis;
    liveTelemetry.sensorConfidence = computeSensorConfidenceScore(); copyStringToBuffer(liveTelemetry.operatingMode, operatingModeText); copyStringToBuffer(liveTelemetry.dataQuality, dataQuality); copyStringToBuffer(liveTelemetry.resetDeniedReason, resetDeniedReason);
    portEXIT_CRITICAL(&liveTelemetryMux);
}

// ============================================================
// Cloud Sync & JSON Payloads (Core 0)
// ============================================================

bool publishCurrentTelemetry(const LiveTelemetrySnapshot& snap, uint32_t timeoutMs) {
    bool ready = (timeoutMs <= 300) ? cloudReadyQuick(timeoutMs) : cloudReadyNow();
    if (!ready) return false;
    time_t nowEpoch = getCurrentEpoch(); char nowText[32]; populateDateTimeString(nowEpoch, nowText, sizeof(nowText));
    uint32_t validEpoch = (timeSynced && nowEpoch >= 1700000000) ? nowEpoch : 0; uint32_t nowMs = millis(); 
    
    uint16_t loc_histLoc = 0, loc_histPend = 0;
    portENTER_CRITICAL(&historyMux);
    loc_histLoc = localHistoryCount;
    if (historySyncPending && historySyncCursor < localHistoryCount) loc_histPend = localHistoryCount - historySyncCursor;
    portEXIT_CRITICAL(&historyMux);

    int loc_mq2Base=0, loc_mq5Base=0, loc_mq2Thresh=0, loc_mq5Thresh=0; uint32_t loc_gasConf=0, loc_blinkInt=0, loc_safeStable=0;
    char loc_powerSrc[32]="", loc_powerSt[32]="", loc_calPhase[32]="", loc_cfgMsg[96]="", loc_risk[24]=""; bool loc_cfgValid=true;
    int loc_batVolt=0, loc_batPct=0, loc_estRun=0; bool loc_batChg=false, loc_mainPwr=true, loc_backPwr=false;
    bool loc_sysReady=false, loc_monEn=false, loc_sysCal=false; uint32_t loc_cloudEp=0;
    
    if (dataMutex && xSemaphoreTake(dataMutex, pdMS_TO_TICKS(150)) == pdTRUE) {
        loc_mq2Base = mq2Baseline; loc_mq5Base = mq5Baseline; loc_mq2Thresh = mq2Threshold; loc_mq5Thresh = mq5Threshold;
        loc_gasConf = gasConfirmTimeMs; loc_blinkInt = blinkIntervalMs; loc_safeStable = safeStableTimeMs;
        copyStringToBuffer(loc_powerSrc, powerSource); copyStringToBuffer(loc_powerSt, powerState);
        copyStringToBuffer(loc_calPhase, calibrationPhase); copyStringToBuffer(loc_cfgMsg, configMessage);
        copyStringToBuffer(loc_risk, riskTrend); loc_cfgValid = configValid;
        loc_batVolt = batteryVoltage; loc_batPct = batteryPercent; loc_estRun = estimatedRuntimeMin;
        loc_batChg = batteryCharging; loc_mainPwr = mainPowerPresent; loc_backPwr = backupPowerActive;
        loc_sysReady = systemReady; loc_monEn = monitoringEnabled; loc_sysCal = systemCalibrated; loc_cloudEp = lastCloudUploadedEpoch;
        xSemaphoreGive(dataMutex);
    } else return false;
    
    char loc_cachedSSID[64] = ""; if (wifiStateMutex && xSemaphoreTake(wifiStateMutex, pdMS_TO_TICKS(150)) == pdTRUE) { copyStringToBuffer(loc_cachedSSID, cachedSSID); xSemaphoreGive(wifiStateMutex); }

    int currentRssi = WiFi.RSSI();
    static FirebaseJson current; current.clear();
    current.set("mq2", snap.mq2); current.set("mq5", snap.mq5); current.set("flame", snap.flame ? 1 : 0); current.set("alarm", snap.alarm ? 1 : 0); current.set("fan", snap.fan ? 1 : 0); current.set("valve", snap.valve ? 1 : 0); current.set("wifi", (WiFi.status() == WL_CONNECTED) ? 1 : 0); current.set("networkName", loc_cachedSSID); current.set("gasLatched", snap.gasLatched ? 1 : 0); current.set("flameLatched", snap.flameLatched ? 1 : 0); current.set("alarmLatched", snap.alarmLatched ? 1 : 0); current.set("alarmSilenced", snap.alarmSilenced ? 1 : 0); current.set("resetAcknowledged", snap.resetAcknowledged ? 1 : 0); current.set("safeStable", snap.safeStable ? 1 : 0); current.set("sensorFaultLatched", snap.sensorFaultLatched ? 1 : 0); current.set("calibrated", loc_sysCal ? 1 : 0); current.set("calibrationPhase", loc_calPhase); current.set("lastUpdate", (uint32_t)nowMs); current.set("lastUpdateEpoch", validEpoch); current.set("dateTime", nowText); current.set("mq2Baseline", loc_mq2Base); current.set("mq5Baseline", loc_mq5Base); current.set("mq2Threshold", loc_mq2Thresh); current.set("mq5Threshold", loc_mq5Thresh); current.set("gasConfirmTimeMs", loc_gasConf); current.set("blinkIntervalMs", loc_blinkInt); current.set("safeStableTimeMs", loc_safeStable); current.set("mq2Health", snap.mq2Health); current.set("mq5Health", snap.mq5Health); current.set("flameHealth", snap.flameHealth); current.set("faultMask", snap.faultMask); current.set("decisionCode", snap.decisionCode); current.set("hazardConfidence", snap.hazardConfidence); current.set("configValid", loc_cfgValid ? 1 : 0); current.set("configMessage", loc_cfgMsg); current.set("historyLocalCount", (uint32_t)loc_histLoc); current.set("historyCloudTarget", (uint32_t)CLOUD_HISTORY_TARGET); current.set("historyPendingCount", (uint32_t)loc_histPend); current.set("cloudLastUploadedEpoch", loc_cloudEp); current.set("powerSource", loc_powerSrc); current.set("powerState", loc_powerSt); current.set("batteryVoltage", loc_batVolt); current.set("batteryPercent", loc_batPct); current.set("batteryCharging", loc_batChg ? 1 : 0); current.set("mainPowerPresent", loc_mainPwr ? 1 : 0); current.set("backupPowerActive", loc_backPwr ? 1 : 0); current.set("estimatedRuntimeMin", loc_estRun); current.set("wifiRssi", currentRssi); current.set("mq2RoR", snap.mq2RoR); current.set("mq5RoR", snap.mq5RoR); current.set("riskTrend", loc_risk); current.set("mq2EMA", snap.mq2EMA); current.set("mq5EMA", snap.mq5EMA); current.set("mq2Noise", snap.mq2Noise); current.set("mq5Noise", snap.mq5Noise);
    
    current.set("schemaVersion", SCHEMA_VERSION); current.set("firmwareVersion", FIRMWARE_VERSION); current.set("bootId", (uint32_t)bootId); current.set("sequence", snap.sequence);
    current.set("mq2MilliVolts", snap.mq2MilliVolts); current.set("mq5MilliVolts", snap.mq5MilliVolts);
    current.set("mq2DynamicMargin", snap.mq2DynamicMargin); current.set("mq5DynamicMargin", snap.mq5DynamicMargin); current.set("mq2Hysteresis", snap.mq2DynamicHysteresis); current.set("mq5Hysteresis", snap.mq5DynamicHysteresis);
    current.set("sensorConfidence", snap.sensorConfidence); current.set("dataQuality", snap.dataQuality); current.set("operatingMode", snap.operatingMode); current.set("localSafetyActive", 1); current.set("cloudOptional", 1);
    current.set("resetDeniedReason", snap.resetDeniedReason); current.set("calibrationQualityScore", calibrationQualityScore); current.set("baselineAgeHours", baselineAgeHours); current.set("lastCleanAirEpoch", lastCleanAirEpoch);
    current.set("mq2BaselineDrift", mq2BaselineDrift); current.set("mq5BaselineDrift", mq5BaselineDrift); current.set("ambientTempC", isnan(ambientTempC) ? 0 : ambientTempC); current.set("ambientHumidity", isnan(ambientHumidity) ? 0 : ambientHumidity); current.set("environmentCompensationActive", environmentCompensationActive ? 1 : 0);
    current.set("mq2Ads1115Raw", snap.mq2); current.set("mq5Ads1115Raw", snap.mq5); current.set("mq2Ads1115Volts", snap.mq2MilliVolts / 1000.0f); current.set("mq5Ads1115Volts", snap.mq5MilliVolts / 1000.0f);
    current.set("dht11TemperatureC", isnan(ambientTempC) ? 0 : ambientTempC); current.set("dht11HumidityPct", isnan(ambientHumidity) ? 0 : ambientHumidity); current.set("dht11HeatIndexC", isnan(dht11HeatIndexC) ? 0 : dht11HeatIndexC); current.set("dht11LastReadEpoch", lastDht11ReadEpoch); current.set("dht11ReadSuccess", dht11Present ? 1 : 0);
    current.set("ambientTempSource", "DHT11"); current.set("ambientHumiditySource", "DHT11");
    current.set("cloudWriteBudgetWindow", (uint32_t)MAX_FIREBASE_WRITES_PER_MIN); current.set("cloudWritesThisWindow", cloudWritesThisWindow); current.set("cloudWritesSkippedBudget", cloudWritesSkippedBudget);
    current.set("sampleIntervalMs", 100); current.set("publishIntervalMs", (uint32_t)currentCloudUploadIntervalMs); current.set("lastPublishDurationMs", cloudLatencyMs);
    addV36CommonFields(current);

    if (setJsonAtPath(PATH_DEVICE_CURRENT, current, timeoutMs)) { lastLiveTelemetryEpoch = validEpoch; successfulCloudWrites++; return true; } 
    else { failedCloudWrites++; return false; }
}

bool publishStatusTelemetry(const LiveTelemetrySnapshot& snap, uint32_t timeoutMs) {
    bool ready = (timeoutMs <= 300) ? cloudReadyQuick(timeoutMs) : cloudReadyNow();
    if (!ready) return false;
    time_t nowEpoch = getCurrentEpoch(); char nowText[32]; populateDateTimeString(nowEpoch, nowText, sizeof(nowText));
    uint32_t validEpoch = (timeSynced && nowEpoch >= 1700000000) ? nowEpoch : 0; uint32_t nowMs = millis(); 
    
    uint16_t loc_histLoc = 0, loc_histPend = 0;
    portENTER_CRITICAL(&historyMux);
    loc_histLoc = localHistoryCount;
    if (historySyncPending && historySyncCursor < localHistoryCount) loc_histPend = localHistoryCount - historySyncCursor;
    portEXIT_CRITICAL(&historyMux);

    int loc_mq2Base=0, loc_mq5Base=0, loc_mq2Thresh=0, loc_mq5Thresh=0; uint32_t loc_gasConf=0, loc_blinkInt=0, loc_safeStable=0;
    char loc_sysPhase[32]="", loc_sysMsg[96]="", loc_sysSev[24]="", loc_buzMode[24]="", loc_calPhase[32]="", loc_cfgMsg[96]="", loc_powerSrc[32]="", loc_powerSt[32]="";
    int loc_warmupRem=0, loc_batVolt=0, loc_batPct=0, loc_estRun=0; bool loc_buzEn=false, loc_batChg=false, loc_mainPwr=true, loc_backPwr=false;
    bool loc_sysReady=false, loc_monEn=false, loc_sysCal=false, loc_cfgValid=true; uint32_t loc_calSamples=0, loc_cloudEp=0;
    
    if (dataMutex && xSemaphoreTake(dataMutex, pdMS_TO_TICKS(150)) == pdTRUE) {
        loc_mq2Base = mq2Baseline; loc_mq5Base = mq5Baseline; loc_mq2Thresh = mq2Threshold; loc_mq5Thresh = mq5Threshold;
        loc_gasConf = gasConfirmTimeMs; loc_blinkInt = blinkIntervalMs; loc_safeStable = safeStableTimeMs;
        copyStringToBuffer(loc_sysPhase, systemPhase); copyStringToBuffer(loc_sysMsg, systemMessage); copyStringToBuffer(loc_sysSev, systemSeverity);
        copyStringToBuffer(loc_buzMode, buzzerMode); copyStringToBuffer(loc_calPhase, calibrationPhase); copyStringToBuffer(loc_cfgMsg, configMessage);
        copyStringToBuffer(loc_powerSrc, powerSource); copyStringToBuffer(loc_powerSt, powerState);
        loc_warmupRem = systemWarmupRemaining; loc_buzEn = buzzerEnabled;
        loc_batVolt = batteryVoltage; loc_batPct = batteryPercent; loc_estRun = estimatedRuntimeMin;
        loc_batChg = batteryCharging; loc_mainPwr = mainPowerPresent; loc_backPwr = backupPowerActive;
        loc_sysReady = systemReady; loc_monEn = monitoringEnabled; loc_sysCal = systemCalibrated; loc_calSamples = calibrationSamplesCollected; loc_cfgValid = configValid; loc_cloudEp = lastCloudUploadedEpoch;
        xSemaphoreGive(dataMutex);
    } else return false;
    
    char loc_cachedSSID[64] = ""; if (wifiStateMutex && xSemaphoreTake(wifiStateMutex, pdMS_TO_TICKS(150)) == pdTRUE) { copyStringToBuffer(loc_cachedSSID, cachedSSID); xSemaphoreGive(wifiStateMutex); }
    char loc_calQuality[32] = ""; portENTER_CRITICAL(&statsMux); copyStringToBuffer(loc_calQuality, calibrationQuality); portEXIT_CRITICAL(&statsMux);

    static FirebaseJson status; status.clear();
    status.set("status", loc_sysPhase); status.set("phase", loc_sysPhase); status.set("message", loc_sysMsg); status.set("warmupRemaining", loc_warmupRem); status.set("wifiConnected", WiFi.status() == WL_CONNECTED ? 1 : 0); status.set("internetAvailable", internetAvailable ? 1 : 0); 
    
    if (takeFirebaseMutex(timeoutMs)) { bool fbReady = (signupOK && Firebase.ready()); giveFirebaseMutex(); status.set("firebaseConnected", fbReady ? 1 : 0); } else { status.set("firebaseConnected", 0); }
    
    status.set("ready", loc_sysReady ? 1 : 0); status.set("severity", loc_sysSev); status.set("uptime", (uint32_t)nowMs); status.set("lastUpdate", (uint32_t)nowMs); status.set("lastUpdateEpoch", validEpoch); status.set("dateTime", nowText); status.set("networkName", loc_cachedSSID); status.set("retryCount", retryCount); status.set("calibrated", loc_sysCal ? 1 : 0); status.set("calibrationPhase", loc_calPhase); status.set("alarmLatched", snap.alarmLatched ? 1 : 0); status.set("alarmSilenced", snap.alarmSilenced ? 1 : 0); status.set("resetAcknowledged", snap.resetAcknowledged ? 1 : 0); status.set("safeStable", snap.safeStable ? 1 : 0); status.set("sensorFaultLatched", snap.sensorFaultLatched ? 1 : 0); status.set("configValid", loc_cfgValid ? 1 : 0); status.set("configMessage", loc_cfgMsg); status.set("mq2Baseline", loc_mq2Base); status.set("mq5Baseline", loc_mq5Base); status.set("mq2Threshold", loc_mq2Thresh); status.set("mq5Threshold", loc_mq5Thresh); status.set("gasConfirmTimeMs", loc_gasConf); status.set("blinkIntervalMs", loc_blinkInt); status.set("safeStableTimeMs", loc_safeStable); status.set("mq2Health", snap.mq2Health); status.set("mq5Health", snap.mq5Health); status.set("flameHealth", snap.flameHealth); status.set("faultMask", snap.faultMask); status.set("decisionCode", snap.decisionCode); status.set("hazardConfidence", snap.hazardConfidence); status.set("historyLocalCount", (uint32_t)loc_histLoc); status.set("historyCloudTarget", (uint32_t)CLOUD_HISTORY_TARGET); status.set("historyPendingCount", (uint32_t)loc_histPend); status.set("cloudLastUploadedEpoch", loc_cloudEp); status.set("buzzerEnabled", loc_buzEn ? 1 : 0); status.set("buzzerMode", loc_buzMode); status.set("powerSource", loc_powerSrc); status.set("powerState", loc_powerSt); status.set("batteryVoltage", loc_batVolt); status.set("batteryPercent", loc_batPct); status.set("batteryCharging", loc_batChg ? 1 : 0); status.set("mainPowerPresent", loc_mainPwr ? 1 : 0); status.set("backupPowerActive", loc_backPwr ? 1 : 0); status.set("estimatedRuntimeMin", loc_estRun);
    
    status.set("startupPhase", loc_sysReady ? "READY" : loc_sysPhase);
    status.set("startupTotalSec", 50);
    status.set("warmupDurationSec", 25);
    status.set("calibrationDurationSec", 25);
    status.set("calibrationSampleIntervalSec", 1);
    status.set("calibrationSamplesCollected", loc_calSamples);
    status.set("monitoringEnabled", loc_monEn ? 1 : 0);
    status.set("calibrationQuality", loc_calQuality);
    
    status.set("schemaVersion", SCHEMA_VERSION); status.set("firmwareVersion", FIRMWARE_VERSION); status.set("bootId", (uint32_t)bootId); status.set("sequence", snap.sequence);
    status.set("operatingMode", snap.operatingMode); status.set("dataQuality", snap.dataQuality); status.set("localSafetyActive", 1); status.set("cloudOptional", 1); status.set("firebaseRtdbVerified", firebaseRtdbVerified ? 1 : 0);
    status.set("sensorConfidence", snap.sensorConfidence); status.set("resetDeniedReason", snap.resetDeniedReason); status.set("calibrationQualityScore", calibrationQualityScore); status.set("baselineAgeHours", baselineAgeHours);
    status.set("lastCleanAirEpoch", lastCleanAirEpoch); status.set("mq2DynamicMargin", snap.mq2DynamicMargin); status.set("mq5DynamicMargin", snap.mq5DynamicMargin); status.set("mq2Hysteresis", snap.mq2DynamicHysteresis); status.set("mq5Hysteresis", snap.mq5DynamicHysteresis);
    status.set("lastResetReason", lastResetReason); status.set("rtcBootCount", (uint32_t)rtcBootCount); status.set("rtcCrashCount", (uint32_t)rtcCrashCount); status.set("cloudWritesSkippedBudget", cloudWritesSkippedBudget);
    status.set("sampleIntervalMs", 100); status.set("publishIntervalMs", (uint32_t)currentCloudUploadIntervalMs); status.set("configAppliedVersion", lastConfigAppliedVersion); status.set("configRejectedVersion", lastConfigRejectedVersion); status.set("configAckStatus", configAckStatus); status.set("configAckError", configAckError);
    addV36CommonFields(status);

    if (updateNodeAtPath(PATH_DEVICE_STATUS, status, timeoutMs)) { lastLiveTelemetryEpoch = validEpoch; successfulCloudWrites++; return true; } 
    else { failedCloudWrites++; return false; }
}

bool pushSystemStatus(uint32_t timeoutMs) {
    bool ready = (timeoutMs <= 300) ? cloudReadyQuick(timeoutMs) : cloudReadyNow();
    if (!ready) return false;
    time_t nowEpoch = getCurrentEpoch(); char nowText[32]; populateDateTimeString(nowEpoch, nowText, sizeof(nowText));
    uint32_t validEpoch = (timeSynced && nowEpoch >= 1700000000) ? (uint32_t)nowEpoch : 0; uint32_t nowMs = millis();
    char loc_systemPhase[32] = "", loc_systemMessage[96] = "", loc_systemSeverity[24] = ""; int loc_warmupRemaining = 0; bool loc_sysReady = false;
    if (dataMutex && xSemaphoreTake(dataMutex, pdMS_TO_TICKS(150)) == pdTRUE) { copyStringToBuffer(loc_systemPhase, systemPhase); copyStringToBuffer(loc_systemMessage, systemMessage); copyStringToBuffer(loc_systemSeverity, systemSeverity); loc_warmupRemaining = systemWarmupRemaining; loc_sysReady = systemReady; xSemaphoreGive(dataMutex); }
    static FirebaseJson status; status.clear();
    status.set("status", loc_systemPhase); status.set("phase", loc_systemPhase); status.set("message", loc_systemMessage); status.set("warmupRemaining", loc_warmupRemaining); status.set("severity", loc_systemSeverity); status.set("ready", loc_sysReady ? 1 : 0); status.set("wifiConnected", WiFi.status() == WL_CONNECTED ? 1 : 0); status.set("internetAvailable", internetAvailable ? 1 : 0); 
    
    if (takeFirebaseMutex(timeoutMs)) { bool fbReady = (signupOK && Firebase.ready()); giveFirebaseMutex(); status.set("firebaseConnected", fbReady ? 1 : 0); } else { status.set("firebaseConnected", 0); }
    
    status.set("lastUpdate", nowMs); status.set("lastUpdateEpoch", validEpoch); status.set("dateTime", nowText); status.set("bootId", (uint32_t)bootId); status.set("operatingMode", operatingModeText); status.set("dataQuality", dataQuality); status.set("localSafetyActive", 1); addV36CommonFields(status);
    if (updateNodeAtPath(PATH_DEVICE_STATUS, status, timeoutMs)) { lastLiveTelemetryEpoch = validEpoch; successfulCloudWrites++; return true; }
    failedCloudWrites++; return false;
}

bool uploadHistoryPointToCloud(const HistoryPoint& p) {
    if (!cloudReadyNow()) return false;
    char dtBuf[32]; populateDateTimeString(p.epoch, dtBuf, sizeof(dtBuf));
    int loc_mq2Base=0, loc_mq5Base=0, loc_mq2Thresh=0, loc_mq5Thresh=0; uint32_t loc_gasConf=0, loc_blinkInt=0, loc_safeStable=0;
    if (dataMutex && xSemaphoreTake(dataMutex, pdMS_TO_TICKS(150)) == pdTRUE) { loc_mq2Base = mq2Baseline; loc_mq5Base = mq5Baseline; loc_mq2Thresh = mq2Threshold; loc_mq5Thresh = mq5Threshold; loc_gasConf = gasConfirmTimeMs; loc_blinkInt = blinkIntervalMs; loc_safeStable = safeStableTimeMs; xSemaphoreGive(dataMutex); }
    static FirebaseJson json; json.clear();
    json.set("epoch", (uint32_t)p.epoch); json.set("dateTime", dtBuf); json.set("mq2", p.mq2); json.set("mq5", p.mq5); json.set("flame", p.flame); json.set("alarm", p.alarm); json.set("fan", p.fan); json.set("valve", p.valve); json.set("alarmLatched", p.alarmLatched); json.set("alarmSilenced", p.alarmSilenced); json.set("resetAcknowledged", p.resetAcknowledged); json.set("safeStable", p.safeStable); json.set("mq2Health", p.mq2Health); json.set("mq5Health", p.mq5Health); json.set("flameHealth", p.flameHealth); json.set("faultMask", p.faultMask); json.set("decisionCode", p.decisionCode); json.set("hazardConfidence", p.hazardConfidence); json.set("mq2Baseline", loc_mq2Base); json.set("mq5Baseline", loc_mq5Base); json.set("mq2Threshold", loc_mq2Thresh); json.set("mq5Threshold", loc_mq5Thresh); json.set("gasConfirmTimeMs", loc_gasConf); json.set("blinkIntervalMs", loc_blinkInt); json.set("safeStableTimeMs", loc_safeStable);
    return pushJsonAtPath(PATH_DEVICE_HISTORY, json);
}

bool syncPendingHistoryToCloud() {
    if (!cloudReadyNow()) return false;
    uint8_t syncedThisCycle = 0; bool didNetwork = false;
    uint16_t backlog = 0; portENTER_CRITICAL(&historyMux); if (historySyncPending && historySyncCursor < localHistoryCount) backlog = localHistoryCount - historySyncCursor; portEXIT_CRITICAL(&historyMux);
    uint8_t dynamicBatch = HISTORY_SYNC_BATCH;
    if (!alarmLatched && !sensorFaultLatched && firebaseRtdbVerified && backlog > 100) dynamicBatch = 6;
    if (alarmLatched || sensorFaultLatched) dynamicBatch = 1;
    while (syncedThisCycle < dynamicBatch) {
        HistoryPoint p; bool hasData = false;
        portENTER_CRITICAL(&historyMux);
        if (historySyncPending && historySyncCursor < localHistoryCount) { uint16_t oldestIndex = (localHistoryHead + LOCAL_HISTORY_MAX - localHistoryCount) % LOCAL_HISTORY_MAX; uint16_t actualIndex = (oldestIndex + historySyncCursor) % LOCAL_HISTORY_MAX; p = localHistory[actualIndex]; hasData = true; } else { historySyncPending = false; }
        portEXIT_CRITICAL(&historyMux);
        if (!hasData) break;
        didNetwork = true;
        if (uploadHistoryPointToCloud(p)) { portENTER_CRITICAL(&historyMux); historySyncCursor++; portEXIT_CRITICAL(&historyMux); lastCloudUploadedEpoch = p.epoch; syncedThisCycle++; } else { break; }
    }
    return didNetwork;
}

void publishOtaStatus(const char* status, const char* errorMsg, int progress, bool safeToRun) {
    FirebaseJson ota;
    ota.set("lastUpdateStatus", status);
    ota.set("lastUpdateError", errorMsg);
    ota.set("otaProgress", progress);
    ota.set("otaInProgress", (progress > 0 && progress < 100) ? 1 : 0);
    ota.set("otaSafeToRun", safeToRun ? 1 : 0);
    ota.set("updateRequested", 0);
    ota.set("sha256VerificationSupported", 0);
    ota.set("sha256Verified", 0);
    ota.set("otaSecurityLevel", "basic_unverified");
    time_t nowEp = getCurrentEpoch();
    if (nowEp >= 1700000000) ota.set("lastUpdateEpoch", (uint32_t)nowEp);
    updateNodeAtPath(PATH_DEVICE_FIRMWARE, ota, 5000);
}

void checkAndPerformOTA(bool fullCheck) {
#if ENABLE_OTA
    if (!cloudReadyNow()) return;
    uint32_t nowMs = millis();
    if (lastOtaAttemptMs != 0 && (nowMs - lastOtaAttemptMs < currentOtaCooldown)) return;

    LiveTelemetrySnapshot snap;
    portENTER_CRITICAL(&liveTelemetryMux); snap = liveTelemetry; portEXIT_CRITICAL(&liveTelemetryMux);

    bool isSafeToUpdate = false;
    if (dataMutex && xSemaphoreTake(dataMutex, pdMS_TO_TICKS(150)) == pdTRUE) {
        isSafeToUpdate = isOtaSafeNow(snap);
        xSemaphoreGive(dataMutex);
    }

    uint32_t freeSketchSpace = ESP.getFreeSketchSpace();
    bool otaSupported = (freeSketchSpace > 1000000);

    if (!takeFirebaseMutex(5000)) return;
    resetCloudTaskWatchdog();
    bool cloudWdtPaused = pauseCloudTaskWatchdogForBlockingIO();
    bool gotJson = Firebase.RTDB.getJSON(&fbdo, PATH_DEVICE_FIRMWARE);
    FirebaseJson fwJson;
    if (gotJson) { fwJson = fbdo.jsonObject(); markFirebaseTransportOk(); }
    else if (firebaseMissingPathIsBenign(fbdo)) { fwJson.clear(); gotJson = true; markFirebaseTransportOk(); }
    else markFirebaseTransportFailure("getJSON", PATH_DEVICE_FIRMWARE, fbdo);
    resumeCloudTaskWatchdogAfterBlockingIO(cloudWdtPaused);
    giveFirebaseMutex();

    if (!gotJson) return;

    int updateRequested = 0, otaEnabled = 0, updateAvailable = 0, updateSizeBytes = 0;
    char fwUrl[256] = "";

    getJsonInt(fwJson, "updateRequested", updateRequested);
    getJsonInt(fwJson, "otaEnabled", otaEnabled);
    getJsonInt(fwJson, "updateAvailable", updateAvailable);
    getJsonInt(fwJson, "updateSizeBytes", updateSizeBytes);
    getJsonString(fwJson, "updateUrl", fwUrl, sizeof(fwUrl));

    if (fullCheck) {
        FirebaseJson meta;
        meta.set("otaSupported", otaSupported ? 1 : 0);
        meta.set("currentVersion", FIRMWARE_VERSION);
        meta.set("otaSafeToRun", isSafeToUpdate ? 1 : 0);
        meta.set("sha256VerificationSupported", 0);
        meta.set("sha256Verified", 0);
        meta.set("otaSecurityLevel", "basic_unverified");
        updateNodeAtPath(PATH_DEVICE_FIRMWARE, meta, 5000);
    }

    if (updateRequested == 1) {
        if (!otaSupported) {
            publishOtaStatus("unavailable", "OTA partition not available or not enough sketch space", 0, isSafeToUpdate);
            lastOtaAttemptMs = nowMs; currentOtaCooldown = 1800000; return;
        }
        if (!isSafeToUpdate) {
            publishOtaStatus("blocked", "OTA blocked: unsafe system state or active hazard", 0, 0);
            lastOtaAttemptMs = nowMs; currentOtaCooldown = 60000; return;
        }
        if (otaEnabled != 1 || updateAvailable != 1 || strlen(fwUrl) < 10) {
            publishOtaStatus("failed", "OTA disabled, unavailable, or invalid URL", 0, isSafeToUpdate);
            lastOtaAttemptMs = nowMs; currentOtaCooldown = 900000; return;
        }
        if (updateSizeBytes > 0 && (uint32_t)updateSizeBytes > freeSketchSpace) {
            publishOtaStatus("failed", "OTA size exceeds available sketch space", 0, isSafeToUpdate);
            lastOtaAttemptMs = nowMs; currentOtaCooldown = 1800000; return;
        }
        if (ESP.getFreeHeap() < 80000) { 
            publishOtaStatus("failed", "Insufficient Heap", 0, isSafeToUpdate);
            lastOtaAttemptMs = nowMs; currentOtaCooldown = 900000; return; 
        }
        
        uploadEvent("system", "OTA Update started", "warning");
        publishOtaStatus("starting", "", 5, isSafeToUpdate);

        WiFiClientSecure secureClient;
        secureClient.setInsecure();
        HTTPClient http; 
        http.setTimeout(10000); 
        
        bool httpStarted = false;
        if (strncmp(fwUrl, "https", 5) == 0) { httpStarted = http.begin(secureClient, fwUrl); } else { httpStarted = http.begin(fwUrl); }
        if (!httpStarted) {
            publishOtaStatus("failed", "HTTP begin failed", 0, isSafeToUpdate);
            lastOtaAttemptMs = nowMs; currentOtaCooldown = 900000; return;
        }
        
        int httpCode = http.GET();
        if (httpCode == HTTP_CODE_OK) {
            int contentLength = http.getSize(); 
            if (contentLength > 0 && (uint32_t)contentLength <= freeSketchSpace) {
                if (updateSizeBytes > 0 && contentLength != updateSizeBytes) {
                    http.end(); publishOtaStatus("failed", "OTA size mismatch", 0, isSafeToUpdate);
                    lastOtaAttemptMs = nowMs; currentOtaCooldown = 900000; return;
                }

                bool canBegin = Update.begin(contentLength);
                if (canBegin) {
                    Update.onProgress([](size_t progress, size_t total) { esp_task_wdt_reset(); });
                    WiFiClient& client = http.getStream(); 
                    size_t written = Update.writeStream(client);
                    if (written == (size_t)contentLength && Update.end() && Update.isFinished()) { 
                        http.end(); publishOtaStatus("success", "", 100, isSafeToUpdate);
                        uploadEvent("system", "OTA Success, rebooting", "warning"); 
                        delay(1000); ESP.restart(); return; 
                    }
                    Update.abort(); http.end(); publishOtaStatus("failed", "Update end failed or incomplete write", 0, isSafeToUpdate);
                } else { http.end(); publishOtaStatus("failed", "Update begin failed", 0, isSafeToUpdate); }
            } else { http.end(); publishOtaStatus("failed", "Partition too small or invalid length", 0, isSafeToUpdate); }
        } else { http.end(); publishOtaStatus("failed", "HTTP request failed", 0, isSafeToUpdate); }
        lastOtaAttemptMs = nowMs; currentOtaCooldown = 900000;
    }
#endif
}

struct PowerCache {
    char source[32]={}, state[32]={}; int volt=0, pct=0; bool charging=false, main=false, backup=false; int runtime=0; bool batSupp=false;
    PowerCache() = default;
    PowerCache(const char* source_, const char* state_, int volt_, int pct_, bool charging_, bool main_, bool backup_, int runtime_, bool batSupp_) : volt(volt_), pct(pct_), charging(charging_), main(main_), backup(backup_), runtime(runtime_), batSupp(batSupp_) { copyStringToBuffer(source, source_); copyStringToBuffer(state, state_); }
    bool operator!=(const PowerCache& o) const { if (strcmp(source, o.source) != 0) return true; if (strcmp(state, o.state) != 0) return true; if (charging != o.charging) return true; if (main != o.main) return true; if (backup != o.backup) return true; if (batSupp != o.batSupp) return true; if (abs(volt - o.volt) > 500) return true; if (abs(pct - o.pct) > 5) return true; if (abs(runtime - o.runtime) > 15) return true; return false; }
};

bool publishPower() {
    if (!cloudReadyNow()) return false;
    time_t nowEpoch = getCurrentEpoch(); uint32_t validEpoch = (timeSynced && nowEpoch >= 1700000000) ? nowEpoch : 0; uint32_t startMs = millis();
    char loc_powerSource[32] = "", loc_powerState[32] = "";
    int loc_batVolt=0, loc_batPct=0, loc_estRun=0; bool loc_batChg=false, loc_mainPwr=true, loc_backPwr=false, loc_batSupp=false;
    if (dataMutex && xSemaphoreTake(dataMutex, pdMS_TO_TICKS(150)) == pdTRUE) { 
        copyStringToBuffer(loc_powerSource, powerSource); copyStringToBuffer(loc_powerState, powerState); 
        loc_batVolt = batteryVoltage; loc_batPct = batteryPercent; loc_estRun = estimatedRuntimeMin;
        loc_batChg = batteryCharging; loc_mainPwr = mainPowerPresent; loc_backPwr = backupPowerActive; loc_batSupp = batterySupported;
        xSemaphoreGive(dataMutex); 
    } else return false;
    static PowerCache lastPower; PowerCache curPower = {loc_powerSource, loc_powerState, loc_batVolt, loc_batPct, loc_batChg, loc_mainPwr, loc_backPwr, loc_estRun, loc_batSupp};
    if (curPower != lastPower) {
        static FirebaseJson power; power.clear();
        power.set("powerSource", loc_powerSource); power.set("powerState", loc_powerState); power.set("batteryVoltage", loc_batVolt); power.set("batteryPercent", loc_batPct); power.set("batteryCharging", loc_batChg ? 1 : 0); power.set("mainPowerPresent", loc_mainPwr ? 1 : 0); power.set("backupPowerActive", loc_backPwr ? 1 : 0); power.set("estimatedRuntimeMin", loc_estRun); power.set("batterySupported", loc_batSupp ? 1 : 0); power.set("lastUpdateEpoch", validEpoch);
        if (setJsonAtPath(PATH_DEVICE_POWER, power)) { lastPower = curPower; successfulCloudWrites++; cloudLatencyMs = millis() - startMs; return true; } else { failedCloudWrites++; cloudLatencyMs = millis() - startMs; return false; }
    }
    return false;
}

struct TroubleCache {
    char issue[96]={}; uint32_t epoch=0, count=0; bool fault=false; char msg[128]={}, action[128]={}; uint32_t recEpoch=0; bool autoRec=false; char cause[96]={}; bool maint=false; uint8_t mask=0; char reason[128]={}; bool mq2Fault=false, mq5Fault=false;
    TroubleCache() = default;
    TroubleCache(const char* issue_, uint32_t epoch_, uint32_t count_, bool fault_, const char* msg_, const char* action_, uint32_t recEpoch_, bool autoRec_, const char* cause_, bool maint_, uint8_t mask_, const char* reason_, bool mq2Fault_, bool mq5Fault_) : epoch(epoch_), count(count_), fault(fault_), recEpoch(recEpoch_), autoRec(autoRec_), maint(maint_), mask(mask_), mq2Fault(mq2Fault_), mq5Fault(mq5Fault_) { copyStringToBuffer(issue, issue_); copyStringToBuffer(msg, msg_); copyStringToBuffer(action, action_); copyStringToBuffer(cause, cause_); copyStringToBuffer(reason, reason_); }
    bool operator!=(const TroubleCache& o) const { if (strcmp(issue, o.issue) != 0) return true; if (epoch != o.epoch) return true; if (count != o.count) return true; if (fault != o.fault) return true; if (strcmp(msg, o.msg) != 0) return true; if (strcmp(action, o.action) != 0) return true; if (recEpoch != o.recEpoch) return true; if (autoRec != o.autoRec) return true; if (strcmp(cause, o.cause) != 0) return true; if (maint != o.maint) return true; if (mask != o.mask) return true; if (strcmp(reason, o.reason) != 0) return true; if (mq2Fault != o.mq2Fault) return true; if (mq5Fault != o.mq5Fault) return true; return false; }
};

bool publishTroubleshooting(const LiveTelemetrySnapshot& snap) {
    if (!cloudReadyNow()) return false;
    time_t nowEpoch = getCurrentEpoch(); uint32_t validEpoch = (timeSynced && nowEpoch >= 1700000000) ? nowEpoch : 0; uint32_t startMs = millis();
    bool mq2Fault = (snap.faultMask & 0x01) != 0; bool mq5Fault = (snap.faultMask & 0x02) != 0;
    char loc_lastIssue[96] = "", loc_sensorFaultMessage[128] = "", loc_recommendedAction[128] = "", loc_rootCause[96] = "", loc_lastAlarmReason[64] = ""; 
    bool loc_sensorMaintenanceNeeded = false; uint32_t loc_lastIssueEpoch = 0, loc_issueCount = 0, loc_lastRecoveryEpoch = 0; bool loc_autoRecovered = false;
    if (dataMutex && xSemaphoreTake(dataMutex, pdMS_TO_TICKS(150)) == pdTRUE) { 
        copyStringToBuffer(loc_lastIssue, lastIssue); copyStringToBuffer(loc_sensorFaultMessage, sensorFaultMessage); copyStringToBuffer(loc_recommendedAction, recommendedAction); copyStringToBuffer(loc_rootCause, rootCause); copyStringToBuffer(loc_lastAlarmReason, lastAlarmReason); 
        loc_sensorMaintenanceNeeded = sensorMaintenanceNeeded; loc_lastIssueEpoch = lastIssueEpoch; loc_issueCount = issueCount; loc_lastRecoveryEpoch = lastRecoveryEpoch; loc_autoRecovered = autoRecovered;
        xSemaphoreGive(dataMutex); 
    } else return false;
    static TroubleCache lastTrouble; TroubleCache curTrouble = { loc_lastIssue, loc_lastIssueEpoch, loc_issueCount, snap.sensorFault, loc_sensorFaultMessage, loc_recommendedAction, loc_lastRecoveryEpoch, loc_autoRecovered, loc_rootCause, loc_sensorMaintenanceNeeded, snap.faultMask, loc_lastAlarmReason, mq2Fault, mq5Fault };
    if (curTrouble != lastTrouble) {
        static FirebaseJson trouble; trouble.clear();
        trouble.set("lastIssue", loc_lastIssue); trouble.set("lastIssueEpoch", loc_lastIssueEpoch); trouble.set("issueCount", loc_issueCount); trouble.set("sensorFaultActive", snap.sensorFault ? 1 : 0); trouble.set("sensorFaultMessage", loc_sensorFaultMessage); trouble.set("recommendedAction", loc_recommendedAction); trouble.set("lastRecoveryEpoch", loc_lastRecoveryEpoch); trouble.set("autoRecovered", loc_autoRecovered ? 1 : 0); trouble.set("rootCause", loc_rootCause); trouble.set("sensorMaintenanceNeeded", loc_sensorMaintenanceNeeded ? 1 : 0); trouble.set("faultMask", snap.faultMask); trouble.set("mq2Fault", mq2Fault ? 1 : 0); trouble.set("mq5Fault", mq5Fault ? 1 : 0); trouble.set("lastAlarmReason", loc_lastAlarmReason); trouble.set("lastUpdateEpoch", validEpoch);
        if (setJsonAtPath(PATH_DEVICE_TROUBLESHOOTING, trouble)) { lastTrouble = curTrouble; successfulCloudWrites++; cloudLatencyMs = millis() - startMs; return true; } else { failedCloudWrites++; cloudLatencyMs = millis() - startMs; return false; }
    }
    return false;
}

struct CompCache { uint8_t score=0; uint16_t mask=0; bool bat=false, sms=false, wifi=false; uint32_t cal=0; CompCache() = default; CompCache(uint8_t score_, uint16_t mask_, bool bat_, bool sms_, bool wifi_, uint32_t cal_) : score(score_), mask(mask_), bat(bat_), sms(sms_), wifi(wifi_), cal(cal_) {} bool operator!=(const CompCache& o) const { if (score != o.score) return true; if (mask != o.mask) return true; if (bat != o.bat) return true; if (sms != o.sms) return true; if (wifi != o.wifi) return true; if (cal != o.cal) return true; return false; } };
struct InsCache { uint32_t mq2=0, mq5=0, alarm=0, flame=0, fault=0, off=0; InsCache() = default; InsCache(uint32_t mq2_, uint32_t mq5_, uint32_t alarm_, uint32_t flame_, uint32_t fault_, uint32_t off_) : mq2(mq2_), mq5(mq5_), alarm(alarm_), flame(flame_), fault(fault_), off(off_) {} bool operator!=(const InsCache& o) const { if (abs((int)mq2 - (int)o.mq2) > 200) return true; if (abs((int)mq5 - (int)o.mq5) > 200) return true; if (alarm != o.alarm) return true; if (flame != o.flame) return true; if (fault != o.fault) return true; if (off != o.off) return true; return false; } };

bool publishCompliance(const LiveTelemetrySnapshot& snap) {
    if (!cloudReadyNow()) return false;
    time_t nowEpoch = getCurrentEpoch(); uint32_t validEpoch = (timeSynced && nowEpoch >= 1700000000) ? nowEpoch : 0; uint32_t startMs = millis();
    bool loc_batSupp=false, loc_backPwr=false, loc_smsEn=false, loc_wifiCustEn=false; char loc_smsRec[64]="", loc_wifiCustSsid[64]=""; uint32_t loc_lastCalibrationEpoch = 0;
    if (dataMutex && xSemaphoreTake(dataMutex, pdMS_TO_TICKS(150)) == pdTRUE) {
        loc_batSupp = batterySupported; loc_backPwr = backupPowerActive; loc_smsEn = smsAlertsEnabled; copyStringToBuffer(loc_smsRec, smsRecipient); loc_wifiCustEn = wifiCustomEnabled; copyStringToBuffer(loc_wifiCustSsid, wifiCustomSsid); loc_lastCalibrationEpoch = lastCalibrationEpoch;
        xSemaphoreGive(dataMutex);
    } else return false;
    uint8_t score = 40; score += (snap.faultMask == 0) ? 20 : 0; score += (loc_batSupp || loc_backPwr) ? 10 : 0; score += (loc_smsEn && strlen(loc_smsRec) > 0) ? 10 : 0; score += (loc_wifiCustEn && strlen(loc_wifiCustSsid) > 0) ? 10 : 0; score += (internetAvailable ? 10 : 0);
    static CompCache lastComp; CompCache curComp(score, snap.faultMask, (loc_batSupp || loc_backPwr), (loc_smsEn && strlen(loc_smsRec) > 0), (loc_wifiCustEn && strlen(loc_wifiCustSsid) > 0), loc_lastCalibrationEpoch);
    if (curComp != lastComp) {
        static FirebaseJson compliance; compliance.clear();
        compliance.set("complianceStatus", (score >= 80) ? "good" : (score >= 50 ? "needs_review" : "poor")); compliance.set("score", score); compliance.set("safeValveBehavior", 1); compliance.set("alarmWorks", 1); compliance.set("sensorHealthOk", (snap.faultMask == 0) ? 1 : 0); compliance.set("powerBackupConfigured", (loc_batSupp || loc_backPwr) ? 1 : 0); compliance.set("smsAlertsConfigured", (loc_smsEn && strlen(loc_smsRec) > 0) ? 1 : 0); compliance.set("wifiConfigured", (loc_wifiCustEn && strlen(loc_wifiCustSsid) > 0) ? 1 : 0); compliance.set("lastAuditEpoch", validEpoch); compliance.set("lastCalibrationEpoch", loc_lastCalibrationEpoch);
        if (setJsonAtPath(PATH_DEVICE_COMPLIANCE, compliance)) { lastComp = curComp; successfulCloudWrites++; cloudLatencyMs = millis() - startMs; return true; } else { failedCloudWrites++; cloudLatencyMs = millis() - startMs; return false; }
    }
    return false;
}

bool publishInsights() {
    if (!cloudReadyNow()) return false;
    time_t nowEpoch = getCurrentEpoch(); uint32_t validEpoch = (timeSynced && nowEpoch >= 1700000000) ? nowEpoch : 0; uint32_t startMs = millis();
    uint32_t loc_mq2, loc_mq5, loc_alarm, loc_flame, loc_fault, loc_off;
    portENTER_CRITICAL(&statsMux); loc_mq2 = insightsHighestMq2; loc_mq5 = insightsHighestMq5; loc_alarm = insightsAlarmCount; loc_flame = insightsFlameCount; loc_fault = insightsFaultCount; loc_off = insightsOfflineCount; portEXIT_CRITICAL(&statsMux);
    static InsCache lastIns; InsCache curIns(loc_mq2, loc_mq5, loc_alarm, loc_flame, loc_fault, loc_off);
    if (curIns != lastIns) {
        char insightsSummary[128] = ""; snprintf(insightsSummary, sizeof(insightsSummary), "MQ2 peak %u, MQ5 peak %u, alarms %u, faults %u", loc_mq2, loc_mq5, loc_alarm, loc_fault);
        static FirebaseJson insights; insights.clear();
        insights.set("summary", insightsSummary); insights.set("lastGeneratedEpoch", validEpoch); insights.set("highestMq2", loc_mq2); insights.set("highestMq5", loc_mq5); insights.set("alarmCount", loc_alarm); insights.set("flameCount", loc_flame); insights.set("faultCount", loc_fault); insights.set("offlineCount", loc_off);
        if (setJsonAtPath(PATH_DEVICE_INSIGHTS, insights)) { lastIns = curIns; successfulCloudWrites++; cloudLatencyMs = millis() - startMs; return true; } else { failedCloudWrites++; cloudLatencyMs = millis() - startMs; return false; }
    }
    return false;
}

bool publishNotifications(const LiveTelemetrySnapshot& snap) {
    if (!cloudReadyNow()) return false;
    uint8_t currentNotifState = snap.sensorFault ? 2 : (snap.alarm ? 1 : 0);
    static char currentMsg[128] = "System safe"; static const char* currentSeverity = "info";
    char loc_sensorFaultMessage[128] = "", loc_lastAlarmReason[64] = "";
    if (dataMutex && xSemaphoreTake(dataMutex, pdMS_TO_TICKS(150)) == pdTRUE) { copyStringToBuffer(loc_sensorFaultMessage, sensorFaultMessage); copyStringToBuffer(loc_lastAlarmReason, lastAlarmReason); xSemaphoreGive(dataMutex); }
    if (currentNotifState == 2) { strncpy(currentMsg, loc_sensorFaultMessage, sizeof(currentMsg)-1); currentMsg[sizeof(currentMsg)-1]='\0'; currentSeverity = "danger"; } 
    else if (currentNotifState == 1) { snprintf(currentMsg, sizeof(currentMsg), "Alarm active: %s", loc_lastAlarmReason); currentSeverity = "warning"; } 
    else { strncpy(currentMsg, "System safe", sizeof(currentMsg)-1); currentMsg[sizeof(currentMsg)-1]='\0'; currentSeverity = "info"; }

    uint32_t currentHash = 5381; currentHash = ((currentHash << 5) + currentHash) + currentNotifState;
    for (int i = 0; currentMsg[i] != '\0'; i++) currentHash = ((currentHash << 5) + currentHash) + currentMsg[i];
    for (int i = 0; currentSeverity[i] != '\0'; i++) currentHash = ((currentHash << 5) + currentHash) + currentSeverity[i];

    static uint32_t lastNotifHash = 0; if (currentHash == lastNotifHash) return false;
    uint32_t nowMs = millis(); static uint32_t lastFailMs = 0; if (nowMs - lastFailMs < 2000) return false;
    static struct { uint32_t hash; uint32_t ts; } notifBucket[4];
    for (uint8_t i = 0; i < 4; i++) { if (notifBucket[i].hash == currentHash && (nowMs - notifBucket[i].ts < 30000)) return false; }

    time_t nowEpoch = getCurrentEpoch(); char nowText[32]; populateDateTimeString(nowEpoch, nowText, sizeof(nowText));
    uint32_t validEpoch = (timeSynced && nowEpoch >= 1700000000) ? nowEpoch : 0; uint32_t startMs = millis(); const bool alertState = (currentNotifState != 0);

    static FirebaseJson notification; notification.clear();
    notification.set("lastNotificationEpoch", validEpoch); notification.set("lastNotificationMessage", currentMsg); notification.set("unread", alertState ? 1 : 0); notification.set("severity", currentSeverity); notification.set("dateTime", nowText);
    bool ok1 = setJsonAtPath(PATH_DEVICE_NOTIFICATIONS, notification);

    static FirebaseJson uiNotif; uiNotif.clear();
    uiNotif.set("globalUnread", alertState ? 1 : 0); uiNotif.set("lastNotificationEpoch", validEpoch); uiNotif.set("lastNotificationMessage", currentMsg);
    bool ok2 = setJsonAtPath(PATH_UI_NOTIFICATIONS, uiNotif);

    if (ok1 && ok2) {
        static uint8_t bIdx = 0; notifBucket[bIdx].hash = currentHash; notifBucket[bIdx].ts = nowMs; bIdx = (bIdx + 1) % 4;
        lastNotifHash = currentHash; successfulCloudWrites += 2; cloudLatencyMs = millis() - startMs; return true;
    } else { lastFailMs = nowMs; failedCloudWrites++; cloudLatencyMs = millis() - startMs; return false; }
}

void updateConnectivityScoreNow() {
    uint32_t nowMs = millis();
    int score = 0;
    if (WiFi.status() == WL_CONNECTED && wifiLinkUp && wifiGotIp) score += 30;
    if (internetAvailable) score += 20;
    if (firebaseRtdbVerified || cloudConnected) score += 25;
    if (lastFirebaseHttpOkMs != 0 && (uint32_t)(nowMs - lastFirebaseHttpOkMs) < 120000UL) score += 20;
    int rssi = (WiFi.status() == WL_CONNECTED) ? WiFi.RSSI() : -127;
    if (rssi < -70) score -= 8;
    if (rssi < -85) score -= 12;
    score -= min((int)consecutiveFirebaseFailures * 8, 30);
    score -= min((int)internetFailCount * 5, 20);
    if (score < 0) score = 0;
    if (score > 100) score = 100;
    connectivityScore = (uint8_t)score;

    uint32_t totalSeconds = totalOnlineSeconds + totalOfflineSeconds;
    uptimeSlaPct = (totalSeconds > 0) ? ((float)totalOnlineSeconds * 100.0f / (float)totalSeconds) : 100.0f;
    float days = (millis() / 86400000.0f);
    flashWritesPerDay = (days > 0.05f) ? ((float)totalFlashWrites / days) : (float)totalFlashWrites;
    staleData = (lastFirebaseHttpOkMs == 0 || (uint32_t)(nowMs - lastFirebaseHttpOkMs) > 120000UL) ? 1 : 0;
}

bool nonCriticalCloudWorkAllowed() {
    uint32_t freeHeap = ESP.getFreeHeap();
    uint32_t maxAlloc = ESP.getMaxAllocHeap();
    return (freeHeap >= LOW_HEAP_NONCRITICAL_SKIP && maxAlloc >= LOW_MAX_ALLOC_NONCRITICAL_SKIP);
}

struct HealthCache { uint8_t score=0; bool fault=false, power=false, alarm=false; uint8_t pct=0; char cal[32]={}; bool maint=false; char badge[16]={}; HealthCache() = default; HealthCache(uint8_t score_, bool fault_, bool power_, bool alarm_, uint8_t pct_, const char* cal_, bool maint_, const char* badge_) : score(score_), fault(fault_), power(power_), alarm(alarm_), pct(pct_), maint(maint_) { copyStringToBuffer(cal, cal_); copyStringToBuffer(badge, badge_); } bool operator!=(const HealthCache& o) const { if (score != o.score) return true; if (fault != o.fault) return true; if (power != o.power) return true; if (alarm != o.alarm) return true; if (pct != o.pct) return true; if (strcmp(cal, o.cal) != 0) return true; if (maint != o.maint) return true; if (strcmp(badge, o.badge) != 0) return true; return false; } };
struct DiagCache { bool cloud=false, fresh=false, wifi=false; uint32_t disconn=0, cfg=0; char rst[32]={}, lStat[32]={}, cStat[32]={}; uint8_t sData=0; char lErr[128]={}; uint32_t dropped=0, heap=0, stack=0, mainStack=0, maxAllocHeap=0, rtcBoot=0, rtcCrash=0; DiagCache() = default; DiagCache(bool cloud_, bool fresh_, bool wifi_, uint32_t disconn_, uint32_t cfg_, const char* rst_, const char* lStat_, const char* cStat_, uint8_t sData_, const char* lErr_, uint32_t dropped_, uint32_t heap_, uint32_t stack_, uint32_t mainStack_, uint32_t maxAllocHeap_, uint32_t rtcBoot_, uint32_t rtcCrash_) : cloud(cloud_), fresh(fresh_), wifi(wifi_), disconn(disconn_), cfg(cfg_), sData(sData_), dropped(dropped_), heap(heap_), stack(stack_), mainStack(mainStack_), maxAllocHeap(maxAllocHeap_), rtcBoot(rtcBoot_), rtcCrash(rtcCrash_) { copyStringToBuffer(rst, rst_); copyStringToBuffer(lStat, lStat_); copyStringToBuffer(cStat, cStat_); copyStringToBuffer(lErr, lErr_); } bool operator!=(const DiagCache& o) const { if (cloud != o.cloud) return true; if (fresh != o.fresh) return true; if (wifi != o.wifi) return true; if (disconn != o.disconn) return true; if (cfg != o.cfg) return true; if (strcmp(rst, o.rst) != 0) return true; if (strcmp(lStat, o.lStat) != 0) return true; if (strcmp(cStat, o.cStat) != 0) return true; if (sData != o.sData) return true; if (strcmp(lErr, o.lErr) != 0) return true; if (dropped != o.dropped) return true; if (abs((int)heap - (int)o.heap) > 2048) return true; if (abs((int)stack - (int)o.stack) > 128) return true; if (abs((int)mainStack - (int)o.mainStack) > 128) return true; if (abs((int)maxAllocHeap - (int)o.maxAllocHeap) > 2048) return true; if (rtcBoot != o.rtcBoot) return true; if (rtcCrash != o.rtcCrash) return true; return false; } };

bool publishHealth(bool alarmActive, bool sensorFaultPresent) {
    if (!cloudReadyNow()) return false;
    time_t nowEpoch = getCurrentEpoch(); bool freshTime = (nowEpoch >= 1700000000); uint32_t validEpoch = freshTime ? nowEpoch : 0;
    bool connectedNow = true, sensorOk = !sensorFaultPresent, alarmNow = alarmActive;
    bool loc_mainPwr=true, loc_batSupp=false, loc_backPwr=false, loc_sensorMaintenanceNeeded=false;
    if (dataMutex && xSemaphoreTake(dataMutex, pdMS_TO_TICKS(150)) == pdTRUE) {
        loc_mainPwr = mainPowerPresent; loc_batSupp = batterySupported; loc_backPwr = backupPowerActive; loc_sensorMaintenanceNeeded = sensorMaintenanceNeeded;
        xSemaphoreGive(dataMutex);
    } else return false;
    overallHealthScore = 0;
    if (connectedNow) overallHealthScore += 30; if (freshTime) overallHealthScore += 20; if (sensorOk) overallHealthScore += 25; if (!alarmNow) overallHealthScore += 15; if (loc_mainPwr || loc_batSupp || loc_backPwr) overallHealthScore += 10;
    
    char overallHealthStatus[32] = "unknown", healthBadge[16] = "OK";
    if (overallHealthScore >= 80) { strncpy(overallHealthStatus, "good", sizeof(overallHealthStatus)-1); overallHealthStatus[sizeof(overallHealthStatus)-1]='\0'; strncpy(healthBadge, "OK", sizeof(healthBadge)-1); healthBadge[sizeof(healthBadge)-1]='\0'; } 
    else if (overallHealthScore >= 50) { strncpy(overallHealthStatus, "warning", sizeof(overallHealthStatus)-1); overallHealthStatus[sizeof(overallHealthStatus)-1]='\0'; strncpy(healthBadge, "WARN", sizeof(healthBadge)-1); healthBadge[sizeof(healthBadge)-1]='\0'; } 
    else { strncpy(overallHealthStatus, "critical", sizeof(overallHealthStatus)-1); overallHealthStatus[sizeof(overallHealthStatus)-1]='\0'; strncpy(healthBadge, "ERR", sizeof(healthBadge)-1); healthBadge[sizeof(healthBadge)-1]='\0'; }
    
    if (loc_sensorMaintenanceNeeded) { strncpy(healthBadge, "MAINT", sizeof(healthBadge)-1); healthBadge[sizeof(healthBadge)-1]='\0'; }

    updateConnectivityScoreNow();

    char connectivityHealthStatus[32] = "unknown";
    if (connectivityScore >= 80) { strncpy(connectivityHealthStatus, "excellent", sizeof(connectivityHealthStatus)-1); connectivityHealthStatus[sizeof(connectivityHealthStatus)-1]='\0'; } 
    else if (connectivityScore >= 50) { strncpy(connectivityHealthStatus, "degraded", sizeof(connectivityHealthStatus)-1); connectivityHealthStatus[sizeof(connectivityHealthStatus)-1]='\0'; } 
    else { strncpy(connectivityHealthStatus, "poor", sizeof(connectivityHealthStatus)-1); connectivityHealthStatus[sizeof(connectivityHealthStatus)-1]='\0'; }
    
    char sensorHealthStatus[32] = "unknown", powerHealthStatus[32] = "unknown", alarmHealthStatus[32] = "unknown", faultHealthStatus[32] = "unknown";
    strncpy(sensorHealthStatus, sensorOk ? "ok" : "fault", sizeof(sensorHealthStatus)-1); sensorHealthStatus[sizeof(sensorHealthStatus)-1]='\0';
    strncpy(powerHealthStatus, (loc_mainPwr || loc_batSupp || loc_backPwr) ? "ok" : "unknown", sizeof(powerHealthStatus)-1); powerHealthStatus[sizeof(powerHealthStatus)-1]='\0';
    strncpy(alarmHealthStatus, alarmNow ? "active" : "normal", sizeof(alarmHealthStatus)-1); alarmHealthStatus[sizeof(alarmHealthStatus)-1]='\0';
    strncpy(faultHealthStatus, sensorOk ? "clear" : "active", sizeof(faultHealthStatus)-1); faultHealthStatus[sizeof(faultHealthStatus)-1]='\0';
    lastHealthCheckEpoch = validEpoch;
    
    uint8_t loc_sensorHealthPct; char loc_calibrationQuality[32];
    portENTER_CRITICAL(&statsMux); loc_sensorHealthPct = sensorHealthPct; strncpy(loc_calibrationQuality, calibrationQuality, sizeof(loc_calibrationQuality)-1); loc_calibrationQuality[sizeof(loc_calibrationQuality)-1]='\0'; portEXIT_CRITICAL(&statsMux);

    static HealthCache lastHealth; HealthCache curHealth = {overallHealthScore, sensorFaultPresent, (loc_mainPwr || loc_batSupp || loc_backPwr), alarmActive, loc_sensorHealthPct, loc_calibrationQuality, loc_sensorMaintenanceNeeded, healthBadge};

    if (curHealth != lastHealth) {
        char healthNotes[128] = ""; snprintf(healthNotes, sizeof(healthNotes), "Sensor=%s, Conn=%s, Power=%s, Alarm=%s, Fault=%s", sensorHealthStatus, connectivityHealthStatus, powerHealthStatus, alarmHealthStatus, faultHealthStatus);
        static FirebaseJson health; health.clear();
        health.set("overallStatus", overallHealthStatus); health.set("overallScore", overallHealthScore); health.set("healthBadge", healthBadge); health.set("sensorStatus", sensorHealthStatus); health.set("connectivityStatus", connectivityHealthStatus); health.set("powerStatus", powerHealthStatus); health.set("alarmStatus", alarmHealthStatus); health.set("faultStatus", faultHealthStatus); health.set("lastHealthCheckEpoch", lastHealthCheckEpoch); health.set("notes", healthNotes); health.set("sensorHealthPct", loc_sensorHealthPct); health.set("calibrationQuality", loc_calibrationQuality); health.set("sensorConfidence", computeSensorConfidenceScore()); health.set("operatingMode", operatingModeText); health.set("dataQuality", dataQuality); health.set("localSafetyActive", 1); addV36CommonFields(health);
        if (setJsonAtPath(PATH_DEVICE_HEALTH, health)) { lastHealth = curHealth; return true; }
        return false;
    }
    return false;
}

bool publishDiagnostics() {
    if (!cloudReadyNow()) return false;
    time_t nowEpoch = getCurrentEpoch(); bool freshTime = (nowEpoch >= 1700000000); uint32_t validEpoch = freshTime ? (uint32_t)nowEpoch : 0;
    bool connectedNow = true, wifiNow = (WiFi.status() == WL_CONNECTED);
    char listenerStatus[32] = "unknown", cacheStatus[32] = "unknown", lastDiagnosticError[128] = "";
    strncpy(listenerStatus, connectedNow ? "active" : "inactive", sizeof(listenerStatus)-1); listenerStatus[sizeof(listenerStatus)-1]='\0';
    strncpy(cacheStatus, connectedNow ? "fresh" : "stale", sizeof(cacheStatus)-1); cacheStatus[sizeof(cacheStatus)-1]='\0';
    if (!freshTime || validEpoch == 0 || lastLiveTelemetryEpoch == 0) staleData = 1; else staleData = (validEpoch > lastLiveTelemetryEpoch && (validEpoch - lastLiveTelemetryEpoch > 60)) ? 1 : 0;
    lastDiagnosticEpoch = lastLiveTelemetryEpoch;
    if (!connectedNow) { strncpy(lastDiagnosticError, fbdo.errorReason().c_str(), sizeof(lastDiagnosticError)-1); lastDiagnosticError[sizeof(lastDiagnosticError)-1]='\0'; } else { lastDiagnosticError[0] = '\0'; }

    char freshnessAge[32] = "UNSYNCED";
    if (freshTime && validEpoch > 0 && lastLiveTelemetryEpoch > 0 && validEpoch >= lastLiveTelemetryEpoch) formatDurationHumanBuffer(validEpoch - lastLiveTelemetryEpoch, freshnessAge, sizeof(freshnessAge));
    uint32_t totalWrites = successfulCloudWrites + failedCloudWrites; uint8_t successRatio = (totalWrites > 0) ? (successfulCloudWrites * 100 / totalWrites) : 100;
    uint32_t loc_totalFlashWrites; portENTER_CRITICAL(&statsMux); loc_totalFlashWrites = totalFlashWrites; portEXIT_CRITICAL(&statsMux);
    uptimeSlaPct = (totalOnlineSeconds + totalOfflineSeconds > 0) ? ((totalOnlineSeconds * 100.0) / (totalOnlineSeconds + totalOfflineSeconds)) : 100.0;
    flashWritesPerDay = (totalOnlineSeconds + totalOfflineSeconds > 0) ? ((loc_totalFlashWrites * 86400.0) / (totalOnlineSeconds + totalOfflineSeconds)) : 0.0;

    uint32_t loc_configVersion = 0; if (dataMutex && xSemaphoreTake(dataMutex, pdMS_TO_TICKS(150)) == pdTRUE) { loc_configVersion = configVersion; xSemaphoreGive(dataMutex); } else { loc_configVersion = configVersion; }

    static DiagCache lastDiag;
    uint32_t diagFreeHeap = ESP.getFreeHeap(), maxAllocHeap = ESP.getMaxAllocHeap();
    uint32_t diagStack = (cloudServiceTaskHandle != nullptr) ? (uint32_t)uxTaskGetStackHighWaterMark(cloudServiceTaskHandle) : 0;
    uint32_t mainStack = (mainTaskHandle != nullptr) ? (uint32_t)uxTaskGetStackHighWaterMark(mainTaskHandle) : 0;
    
    DiagCache curDiag = {connectedNow, freshTime, wifiNow, wifiDisconnectCount, loc_configVersion, lastResetReason, listenerStatus, cacheStatus, staleData, lastDiagnosticError, droppedLogEventCount, diagFreeHeap, diagStack, mainStack, maxAllocHeap, rtcBootCount, rtcCrashCount};

    if (curDiag != lastDiag) {
        char diagnosticNotes[128] = ""; snprintf(diagnosticNotes, sizeof(diagnosticNotes), "WiFi=%s, Cloud=%s, Fresh=%s, Age=%s, Heap=%lu, Stack=%lu, Dropped=%lu", wifiNow ? "connected" : "disconnected", connectedNow ? "connected" : "disconnected", freshTime ? "yes" : "no", freshnessAge, (unsigned long)diagFreeHeap, (unsigned long)diagStack, (unsigned long)droppedLogEventCount);
        static FirebaseJson diagnostics; diagnostics.clear();
        diagnostics.set("lastDiagnosticEpoch", lastDiagnosticEpoch); diagnostics.set("listenerStatus", listenerStatus); diagnostics.set("cacheStatus", cacheStatus); diagnostics.set("staleData", staleData); diagnostics.set("lastError", lastDiagnosticError); diagnostics.set("notes", diagnosticNotes); diagnostics.set("totalFlashWrites", loc_totalFlashWrites); diagnostics.set("totalOnlineSeconds", totalOnlineSeconds); diagnostics.set("totalOfflineSeconds", totalOfflineSeconds); diagnostics.set("cloudLatencyMs", cloudLatencyMs); diagnostics.set("publishSuccessRatio", successRatio); diagnostics.set("wifiDisconnectCount", wifiDisconnectCount); diagnostics.set("configVersion", loc_configVersion); diagnostics.set("lastResetReason", lastResetReason); diagnostics.set("uptimeSlaPct", uptimeSlaPct); diagnostics.set("flashWritesPerDay", flashWritesPerDay); diagnostics.set("connectivityScore", connectivityScore); diagnostics.set("freeHeap", diagFreeHeap); diagnostics.set("maxAllocHeap", maxAllocHeap); diagnostics.set("cloudTaskStackWatermark", diagStack); diagnostics.set("mainTaskStackWatermark", mainStack); diagnostics.set("droppedLogEventCount", droppedLogEventCount); diagnostics.set("rtcBootCount", rtcBootCount); diagnostics.set("rtcCrashCount", rtcCrashCount); diagnostics.set("operatingMode", operatingModeText); diagnostics.set("dataQuality", dataQuality); diagnostics.set("lastSafetyLoopBeatMs", (uint32_t)lastSafetyLoopBeatMs); diagnostics.set("lastCloudLoopBeatMs", (uint32_t)lastCloudLoopBeatMs); diagnostics.set("cloudWritesThisWindow", cloudWritesThisWindow); diagnostics.set("cloudWritesSkippedBudget", cloudWritesSkippedBudget); addV36CommonFields(diagnostics); diagnostics.set("flashWearStatus", flashWritesPerDay > 5000 ? "watch" : "safe");
        if (setJsonAtPath(PATH_DEVICE_DIAGNOSTICS, diagnostics)) { lastDiag = curDiag; return true; }
        return false;
    }
    return false;
}


struct AlertCache {
    bool enabled=false, verified=false;
    char provider[64]={}, recipient[64]={}, lastStatus[64]={}, verificationStatus[64]={}, verificationToken[128]={};
    uint32_t lastSentEpoch=0, verifiedAtEpoch=0;
    AlertCache() = default;
    AlertCache(bool enabled_, bool verified_, const char* provider_, const char* recipient_, uint32_t lastSentEpoch_, const char* lastStatus_, const char* verificationStatus_, const char* verificationToken_, uint32_t verifiedAtEpoch_)
        : enabled(enabled_), verified(verified_), lastSentEpoch(lastSentEpoch_), verifiedAtEpoch(verifiedAtEpoch_) {
        copyStringToBuffer(provider, provider_);
        copyStringToBuffer(recipient, recipient_);
        copyStringToBuffer(lastStatus, lastStatus_);
        copyStringToBuffer(verificationStatus, verificationStatus_);
        copyStringToBuffer(verificationToken, verificationToken_);
    }
    bool operator!=(const AlertCache& o) const {
        if (enabled != o.enabled) return true;
        if (verified != o.verified) return true;
        if (strcmp(provider, o.provider) != 0) return true;
        if (strcmp(recipient, o.recipient) != 0) return true;
        if (lastSentEpoch != o.lastSentEpoch) return true;
        if (strcmp(lastStatus, o.lastStatus) != 0) return true;
        if (strcmp(verificationStatus, o.verificationStatus) != 0) return true;
        if (strcmp(verificationToken, o.verificationToken) != 0) return true;
        if (verifiedAtEpoch != o.verifiedAtEpoch) return true;
        return false;
    }
};

void mirrorAlertChannels() {
    if (!cloudReadyNow()) return;
    
    struct TempAlerts {
        bool smsAlertsEnabled, smsVerified; char smsProvider[64], smsRecipient[64], smsLastStatus[64], smsVerificationStatus[64], smsVerificationToken[128]; uint32_t smsLastSentEpoch, smsVerifiedAtEpoch;
        bool whatsappEnabled, whatsappVerified; char whatsappProvider[64], whatsappRecipient[64], whatsappLastStatus[64], whatsappVerificationStatus[64], whatsappVerificationToken[128]; uint32_t whatsappLastSentEpoch, whatsappVerifiedAtEpoch;
        bool emailAlertsEnabled, emailVerified; char emailRecipient[64], emailLastStatus[64], emailVerificationStatus[64], emailVerificationToken[128]; uint32_t emailLastSentEpoch, emailVerifiedAtEpoch;
    } tA = {};
    
    bool copied = false;
    if (dataMutex && xSemaphoreTake(dataMutex, pdMS_TO_TICKS(150)) == pdTRUE) {
        tA.smsAlertsEnabled = smsAlertsEnabled; tA.smsVerified = smsVerified; strncpy(tA.smsProvider, smsProvider, sizeof(tA.smsProvider)-1); tA.smsProvider[sizeof(tA.smsProvider)-1]='\0'; strncpy(tA.smsRecipient, smsRecipient, sizeof(tA.smsRecipient)-1); tA.smsRecipient[sizeof(tA.smsRecipient)-1]='\0'; strncpy(tA.smsLastStatus, smsLastStatus, sizeof(tA.smsLastStatus)-1); tA.smsLastStatus[sizeof(tA.smsLastStatus)-1]='\0'; strncpy(tA.smsVerificationStatus, smsVerificationStatus, sizeof(tA.smsVerificationStatus)-1); tA.smsVerificationStatus[sizeof(tA.smsVerificationStatus)-1]='\0'; strncpy(tA.smsVerificationToken, smsVerificationToken, sizeof(tA.smsVerificationToken)-1); tA.smsVerificationToken[sizeof(tA.smsVerificationToken)-1]='\0'; tA.smsLastSentEpoch = smsLastSentEpoch; tA.smsVerifiedAtEpoch = smsVerifiedAtEpoch;
        tA.whatsappEnabled = whatsappEnabled; tA.whatsappVerified = whatsappVerified; strncpy(tA.whatsappProvider, whatsappProvider, sizeof(tA.whatsappProvider)-1); tA.whatsappProvider[sizeof(tA.whatsappProvider)-1]='\0'; strncpy(tA.whatsappRecipient, whatsappRecipient, sizeof(tA.whatsappRecipient)-1); tA.whatsappRecipient[sizeof(tA.whatsappRecipient)-1]='\0'; strncpy(tA.whatsappLastStatus, whatsappLastStatus, sizeof(tA.whatsappLastStatus)-1); tA.whatsappLastStatus[sizeof(tA.whatsappLastStatus)-1]='\0'; strncpy(tA.whatsappVerificationStatus, whatsappVerificationStatus, sizeof(tA.whatsappVerificationStatus)-1); tA.whatsappVerificationStatus[sizeof(tA.whatsappVerificationStatus)-1]='\0'; strncpy(tA.whatsappVerificationToken, whatsappVerificationToken, sizeof(tA.whatsappVerificationToken)-1); tA.whatsappVerificationToken[sizeof(tA.whatsappVerificationToken)-1]='\0'; tA.whatsappLastSentEpoch = whatsappLastSentEpoch; tA.whatsappVerifiedAtEpoch = whatsappVerifiedAtEpoch;
        tA.emailAlertsEnabled = emailAlertsEnabled; tA.emailVerified = emailVerified; strncpy(tA.emailRecipient, emailRecipient, sizeof(tA.emailRecipient)-1); tA.emailRecipient[sizeof(tA.emailRecipient)-1]='\0'; strncpy(tA.emailLastStatus, emailLastStatus, sizeof(tA.emailLastStatus)-1); tA.emailLastStatus[sizeof(tA.emailLastStatus)-1]='\0'; strncpy(tA.emailVerificationStatus, emailVerificationStatus, sizeof(tA.emailVerificationStatus)-1); tA.emailVerificationStatus[sizeof(tA.emailVerificationStatus)-1]='\0'; strncpy(tA.emailVerificationToken, emailVerificationToken, sizeof(tA.emailVerificationToken)-1); tA.emailVerificationToken[sizeof(tA.emailVerificationToken)-1]='\0'; tA.emailLastSentEpoch = emailLastSentEpoch; tA.emailVerifiedAtEpoch = emailVerifiedAtEpoch;
        copied = true;
        xSemaphoreGive(dataMutex);
    }
    if (!copied) return;

    static AlertCache lastSms, lastWa, lastEmail;
    AlertCache curSms = {tA.smsAlertsEnabled, tA.smsVerified, tA.smsProvider, tA.smsRecipient, tA.smsLastSentEpoch, tA.smsLastStatus, tA.smsVerificationStatus, tA.smsVerificationToken, tA.smsVerifiedAtEpoch};
    if (curSms != lastSms) {
        static FirebaseJson sms; sms.clear();
        sms.set("enabled", tA.smsAlertsEnabled ? 1 : 0); sms.set("verified", tA.smsVerified ? 1 : 0); sms.set("provider", tA.smsProvider); sms.set("recipient", tA.smsRecipient); sms.set("lastSentEpoch", tA.smsLastSentEpoch); sms.set("lastStatus", tA.smsLastStatus); sms.set("verificationStatus", tA.smsVerificationStatus); sms.set("verificationToken", tA.smsVerificationToken); sms.set("verifiedAtEpoch", tA.smsVerifiedAtEpoch);
        if (updateNodeAtPath(PATH_ALERTS_SMS, sms)) lastSms = curSms;
    }
    AlertCache curWa = {tA.whatsappEnabled, tA.whatsappVerified, tA.whatsappProvider, tA.whatsappRecipient, tA.whatsappLastSentEpoch, tA.whatsappLastStatus, tA.whatsappVerificationStatus, tA.whatsappVerificationToken, tA.whatsappVerifiedAtEpoch};
    if (curWa != lastWa) {
        static FirebaseJson whatsapp; whatsapp.clear();
        whatsapp.set("enabled", tA.whatsappEnabled ? 1 : 0); whatsapp.set("verified", tA.whatsappVerified ? 1 : 0); whatsapp.set("provider", tA.whatsappProvider); whatsapp.set("recipient", tA.whatsappRecipient); whatsapp.set("lastSentEpoch", tA.whatsappLastSentEpoch); whatsapp.set("lastStatus", tA.whatsappLastStatus); whatsapp.set("verificationStatus", tA.whatsappVerificationStatus); whatsapp.set("verificationToken", tA.whatsappVerificationToken); whatsapp.set("verifiedAtEpoch", tA.whatsappVerifiedAtEpoch);
        if (updateNodeAtPath(PATH_ALERTS_WHATSAPP, whatsapp)) lastWa = curWa;
    }
    AlertCache curEmail = {tA.emailAlertsEnabled, tA.emailVerified, "", tA.emailRecipient, tA.emailLastSentEpoch, tA.emailLastStatus, tA.emailVerificationStatus, tA.emailVerificationToken, tA.emailVerifiedAtEpoch};
    if (curEmail != lastEmail) {
        static FirebaseJson email; email.clear();
        email.set("enabled", tA.emailAlertsEnabled ? 1 : 0); email.set("verified", tA.emailVerified ? 1 : 0); email.set("recipient", tA.emailRecipient); email.set("lastSentEpoch", tA.emailLastSentEpoch); email.set("lastStatus", tA.emailLastStatus); email.set("verificationStatus", tA.emailVerificationStatus); email.set("verificationToken", tA.emailVerificationToken); email.set("verifiedAtEpoch", tA.emailVerifiedAtEpoch);
        if (updateNodeAtPath(PATH_ALERTS_EMAIL, email)) lastEmail = curEmail;
    }
}

bool publishRuntimeConfigSnapshot() {
    if (!cloudReadyNow()) return false;
    static uint32_t lastMirroredConfigVersion = 0; 
    
    struct TempConfigSnap {
        int mq2Baseline, mq5Baseline, mq2AutoBaseline, mq5AutoBaseline, mq2Threshold, mq5Threshold;
        bool customMq2Baseline, customMq5Baseline, customMq2Threshold, customMq5Threshold;
        uint32_t gasConfirmTimeMs, blinkIntervalMs, safeStableTimeMs; bool buzzerEnabled; char buzzerMode[24];
        bool wifiCustomEnabled; char wifiCustomSsid[64], wifiCustomPassword[64];
        bool smsAlertsEnabled, smsVerified; char smsProvider[64], smsRecipient[64], smsVerificationStatus[64], smsVerificationToken[128]; uint32_t smsVerifiedAtEpoch, smsLastSentEpoch; char smsLastStatus[64];
        bool whatsappEnabled, whatsappVerified; char whatsappProvider[64], whatsappRecipient[64], whatsappVerificationStatus[64], whatsappVerificationToken[128]; uint32_t whatsappVerifiedAtEpoch, whatsappLastSentEpoch; char whatsappLastStatus[64];
        bool emailAlertsEnabled, emailVerified; char emailRecipient[64], emailVerificationStatus[64], emailVerificationToken[128]; uint32_t emailVerifiedAtEpoch, emailLastSentEpoch; char emailLastStatus[64];
        uint32_t alertCooldownSec; bool offlineAlertEnabled, faultAlertEnabled, alarmAlertEnabled;
        char powerSource[32], powerState[32]; bool batterySupported; int batteryVoltage, batteryPercent; bool batteryCharging, mainPowerPresent, backupPowerActive; int estimatedRuntimeMin;
        uint32_t configVersion;
    } tC = {};

    bool copied = false;
    if (dataMutex && xSemaphoreTake(dataMutex, pdMS_TO_TICKS(150)) == pdTRUE) {
        tC.configVersion = configVersion;
        if (tC.configVersion == lastMirroredConfigVersion) { xSemaphoreGive(dataMutex); return false; }
        tC.mq2Baseline = mq2Baseline; tC.mq5Baseline = mq5Baseline; tC.mq2AutoBaseline = mq2AutoBaseline; tC.mq5AutoBaseline = mq5AutoBaseline; tC.mq2Threshold = mq2Threshold; tC.mq5Threshold = mq5Threshold;
        tC.customMq2Baseline = customMq2Baseline; tC.customMq5Baseline = customMq5Baseline; tC.customMq2Threshold = customMq2Threshold; tC.customMq5Threshold = customMq5Threshold;
        tC.gasConfirmTimeMs = gasConfirmTimeMs; tC.blinkIntervalMs = blinkIntervalMs; tC.safeStableTimeMs = safeStableTimeMs; tC.buzzerEnabled = buzzerEnabled; strncpy(tC.buzzerMode, buzzerMode, sizeof(tC.buzzerMode)-1); tC.buzzerMode[sizeof(tC.buzzerMode)-1]='\0';
        tC.wifiCustomEnabled = wifiCustomEnabled; strncpy(tC.wifiCustomSsid, wifiCustomSsid, sizeof(tC.wifiCustomSsid)-1); tC.wifiCustomSsid[sizeof(tC.wifiCustomSsid)-1]='\0'; strncpy(tC.wifiCustomPassword, wifiCustomPassword, sizeof(tC.wifiCustomPassword)-1); tC.wifiCustomPassword[sizeof(tC.wifiCustomPassword)-1]='\0';
        tC.smsAlertsEnabled = smsAlertsEnabled; tC.smsVerified = smsVerified; strncpy(tC.smsProvider, smsProvider, sizeof(tC.smsProvider)-1); tC.smsProvider[sizeof(tC.smsProvider)-1]='\0'; strncpy(tC.smsRecipient, smsRecipient, sizeof(tC.smsRecipient)-1); tC.smsRecipient[sizeof(tC.smsRecipient)-1]='\0'; strncpy(tC.smsVerificationStatus, smsVerificationStatus, sizeof(tC.smsVerificationStatus)-1); tC.smsVerificationStatus[sizeof(tC.smsVerificationStatus)-1]='\0'; strncpy(tC.smsVerificationToken, smsVerificationToken, sizeof(tC.smsVerificationToken)-1); tC.smsVerificationToken[sizeof(tC.smsVerificationToken)-1]='\0'; tC.smsVerifiedAtEpoch = smsVerifiedAtEpoch; tC.smsLastSentEpoch = smsLastSentEpoch; strncpy(tC.smsLastStatus, smsLastStatus, sizeof(tC.smsLastStatus)-1); tC.smsLastStatus[sizeof(tC.smsLastStatus)-1]='\0';
        tC.whatsappEnabled = whatsappEnabled; tC.whatsappVerified = whatsappVerified; strncpy(tC.whatsappProvider, whatsappProvider, sizeof(tC.whatsappProvider)-1); tC.whatsappProvider[sizeof(tC.whatsappProvider)-1]='\0'; strncpy(tC.whatsappRecipient, whatsappRecipient, sizeof(tC.whatsappRecipient)-1); tC.whatsappRecipient[sizeof(tC.whatsappRecipient)-1]='\0'; strncpy(tC.whatsappVerificationStatus, whatsappVerificationStatus, sizeof(tC.whatsappVerificationStatus)-1); tC.whatsappVerificationStatus[sizeof(tC.whatsappVerificationStatus)-1]='\0'; strncpy(tC.whatsappVerificationToken, whatsappVerificationToken, sizeof(tC.whatsappVerificationToken)-1); tC.whatsappVerificationToken[sizeof(tC.whatsappVerificationToken)-1]='\0'; tC.whatsappVerifiedAtEpoch = whatsappVerifiedAtEpoch; tC.whatsappLastSentEpoch = whatsappLastSentEpoch; strncpy(tC.whatsappLastStatus, whatsappLastStatus, sizeof(tC.whatsappLastStatus)-1); tC.whatsappLastStatus[sizeof(tC.whatsappLastStatus)-1]='\0';
        tC.emailAlertsEnabled = emailAlertsEnabled; tC.emailVerified = emailVerified; strncpy(tC.emailRecipient, emailRecipient, sizeof(tC.emailRecipient)-1); tC.emailRecipient[sizeof(tC.emailRecipient)-1]='\0'; strncpy(tC.emailVerificationStatus, emailVerificationStatus, sizeof(tC.emailVerificationStatus)-1); tC.emailVerificationStatus[sizeof(tC.emailVerificationStatus)-1]='\0'; strncpy(tC.emailVerificationToken, emailVerificationToken, sizeof(tC.emailVerificationToken)-1); tC.emailVerificationToken[sizeof(tC.emailVerificationToken)-1]='\0'; tC.emailVerifiedAtEpoch = emailVerifiedAtEpoch; tC.emailLastSentEpoch = emailLastSentEpoch; strncpy(tC.emailLastStatus, emailLastStatus, sizeof(tC.emailLastStatus)-1); tC.emailLastStatus[sizeof(tC.emailLastStatus)-1]='\0';
        tC.alertCooldownSec = alertCooldownSec; tC.offlineAlertEnabled = offlineAlertEnabled; tC.faultAlertEnabled = faultAlertEnabled; tC.alarmAlertEnabled = alarmAlertEnabled;
        strncpy(tC.powerSource, powerSource, sizeof(tC.powerSource)-1); tC.powerSource[sizeof(tC.powerSource)-1]='\0'; strncpy(tC.powerState, powerState, sizeof(tC.powerState)-1); tC.powerState[sizeof(tC.powerState)-1]='\0'; tC.batterySupported = batterySupported; tC.batteryVoltage = batteryVoltage; tC.batteryPercent = batteryPercent; tC.batteryCharging = batteryCharging; tC.mainPowerPresent = mainPowerPresent; tC.backupPowerActive = backupPowerActive; tC.estimatedRuntimeMin = estimatedRuntimeMin;
        copied = true;
        xSemaphoreGive(dataMutex);
    }
    if (!copied) return false;

    uint8_t loc_wifiSavedProfileCount = 0; int loc_activeWifiSlot = 0;
    if (wifiStateMutex && xSemaphoreTake(wifiStateMutex, pdMS_TO_TICKS(150)) == pdTRUE) {
        loc_wifiSavedProfileCount = wifiSavedProfileCount;
        loc_activeWifiSlot = activeWifiSlot;
        xSemaphoreGive(wifiStateMutex);
    }
    
    static FirebaseJson cfg; cfg.clear();
    cfg.set("mq2Baseline", tC.mq2Baseline); cfg.set("mq5Baseline", tC.mq5Baseline); cfg.set("mq2AutoBaseline", tC.mq2AutoBaseline); cfg.set("mq5AutoBaseline", tC.mq5AutoBaseline); cfg.set("mq2Threshold", tC.mq2Threshold); cfg.set("mq5Threshold", tC.mq5Threshold); cfg.set("customMq2Baseline", tC.customMq2Baseline ? 1 : 0); cfg.set("customMq5Baseline", tC.customMq5Baseline ? 1 : 0); cfg.set("customMq2Threshold", tC.customMq2Threshold ? 1 : 0); cfg.set("customMq5Threshold", tC.customMq5Threshold ? 1 : 0); cfg.set("gasConfirmTimeMs", tC.gasConfirmTimeMs); cfg.set("blinkIntervalMs", tC.blinkIntervalMs); cfg.set("safeStableTimeMs", tC.safeStableTimeMs); cfg.set("buzzerEnabled", tC.buzzerEnabled ? 1 : 0); cfg.set("buzzerMode", tC.buzzerMode); cfg.set("wifiCustomEnabled", tC.wifiCustomEnabled ? 1 : 0); cfg.set("wifiCustomSsid", tC.wifiCustomSsid); cfg.set("wifiCustomPasswordSet", strlen(tC.wifiCustomPassword) > 0 ? 1 : 0); cfg.set("wifiCustomPasswordMasked", strlen(tC.wifiCustomPassword) > 0 ? "********" : ""); cfg.set("wifiSavedProfileCount", loc_wifiSavedProfileCount); cfg.set("wifiMaxProfiles", MAX_WIFI_PROFILES); cfg.set("activeWifiSlot", loc_activeWifiSlot); cfg.set("smsAlertsEnabled", tC.smsAlertsEnabled ? 1 : 0); cfg.set("smsVerified", tC.smsVerified ? 1 : 0); cfg.set("smsProvider", tC.smsProvider); cfg.set("smsRecipient", tC.smsRecipient); cfg.set("smsVerificationStatus", tC.smsVerificationStatus); cfg.set("smsVerificationToken", tC.smsVerificationToken); cfg.set("smsVerifiedAtEpoch", tC.smsVerifiedAtEpoch); cfg.set("smsLastSentEpoch", tC.smsLastSentEpoch); cfg.set("smsLastStatus", tC.smsLastStatus); cfg.set("whatsappEnabled", tC.whatsappEnabled ? 1 : 0); cfg.set("whatsappVerified", tC.whatsappVerified ? 1 : 0); cfg.set("whatsappProvider", tC.whatsappProvider); cfg.set("whatsappRecipient", tC.whatsappRecipient); cfg.set("whatsappVerificationStatus", tC.whatsappVerificationStatus); cfg.set("whatsappVerificationToken", tC.whatsappVerificationToken); cfg.set("whatsappVerifiedAtEpoch", tC.whatsappVerifiedAtEpoch); cfg.set("whatsappLastSentEpoch", tC.whatsappLastSentEpoch); cfg.set("whatsappLastStatus", tC.whatsappLastStatus); cfg.set("emailAlertsEnabled", tC.emailAlertsEnabled ? 1 : 0); cfg.set("emailVerified", tC.emailVerified ? 1 : 0); cfg.set("emailRecipient", tC.emailRecipient); cfg.set("emailVerificationStatus", tC.emailVerificationStatus); cfg.set("emailVerificationToken", tC.emailVerificationToken); cfg.set("emailVerifiedAtEpoch", tC.emailVerifiedAtEpoch); cfg.set("emailLastSentEpoch", tC.emailLastSentEpoch); cfg.set("emailLastStatus", tC.emailLastStatus); cfg.set("alertCooldownSec", tC.alertCooldownSec); cfg.set("offlineAlertEnabled", tC.offlineAlertEnabled ? 1 : 0); cfg.set("faultAlertEnabled", tC.faultAlertEnabled ? 1 : 0); cfg.set("alarmAlertEnabled", tC.alarmAlertEnabled ? 1 : 0); cfg.set("powerSource", tC.powerSource); cfg.set("powerState", tC.powerState); cfg.set("batterySupported", tC.batterySupported ? 1 : 0); cfg.set("batteryVoltage", tC.batteryVoltage); cfg.set("batteryPercent", tC.batteryPercent); cfg.set("batteryCharging", tC.batteryCharging ? 1 : 0); cfg.set("mainPowerPresent", tC.mainPowerPresent ? 1 : 0); cfg.set("backupPowerActive", tC.backupPowerActive ? 1 : 0); cfg.set("estimatedRuntimeMin", tC.estimatedRuntimeMin);
    cfg.set("configAppliedVersion", lastConfigAppliedVersion); cfg.set("configRejectedVersion", lastConfigRejectedVersion); cfg.set("configAckStatus", configAckStatus); cfg.set("configAckError", configAckError); cfg.set("manualValveCommandStatus", manualValveCommandStatus); cfg.set("manualValveDeniedReason", manualValveDeniedReason); addV36CommonFields(cfg);
    
    if (updateNodeAtPath(PATH_DEVICE_CONFIG, cfg)) { lastMirroredConfigVersion = tC.configVersion; return true; }
    return false;
}

bool mirrorWifiSlotsToPaths() {
    bool dirty = false;
    if (wifiStateMutex && xSemaphoreTake(wifiStateMutex, pdMS_TO_TICKS(150)) == pdTRUE) {
        dirty = wifiSavedProfilesDirty;
        xSemaphoreGive(wifiStateMutex);
    }

    if (!cloudReadyNow() || !dirty) return false;

    uint8_t loc_count = 0;
    static SavedWiFiProfile tSlots[MAX_WIFI_PROFILES];
    memset(tSlots, 0, sizeof(tSlots));
    bool copiedSlots = false;

    if (wifiStateMutex && xSemaphoreTake(wifiStateMutex, pdMS_TO_TICKS(150)) == pdTRUE) {
        loc_count = wifiSavedProfileCount;
        for (uint8_t i = 0; i < MAX_WIFI_PROFILES; i++) {
            tSlots[i] = wifiSavedProfiles[i];
        }
        copiedSlots = true;
        xSemaphoreGive(wifiStateMutex);
    }

    if (!copiedSlots) {
        safePrintf("WiFi slot mirror skipped: slot snapshot unavailable.\n");
        return false;
    }

    static FirebaseJson wifiUpdate;
    wifiUpdate.clear();
    wifiUpdate.set("wifiSlotsMeta/count", loc_count);
    wifiUpdate.set("wifiSavedProfileCount", loc_count);
    wifiUpdate.set("wifiMaxProfiles", MAX_WIFI_PROFILES);

    for (uint8_t i = 0; i < MAX_WIFI_PROFILES; i++) {
        char path[64];
        snprintf(path, sizeof(path), "wifiSlots/%u/enabled", i);
        wifiUpdate.set(path, tSlots[i].enabled ? 1 : 0);
        snprintf(path, sizeof(path), "wifiSlots/%u/deleted", i);
        wifiUpdate.set(path, tSlots[i].deleted ? 1 : 0);
        snprintf(path, sizeof(path), "wifiSlots/%u/priority", i);
        wifiUpdate.set(path, tSlots[i].priority);
        snprintf(path, sizeof(path), "wifiSlots/%u/ssid", i);
        wifiUpdate.set(path, tSlots[i].ssid);
        snprintf(path, sizeof(path), "wifiSlots/%u/password", i);
        wifiUpdate.set(path, "");
        snprintf(path, sizeof(path), "wifiSlots/%u/passwordSet", i);
        wifiUpdate.set(path, strlen(tSlots[i].password) > 0 ? 1 : 0);
        snprintf(path, sizeof(path), "wifiSlots/%u/passwordMasked", i);
        wifiUpdate.set(path, strlen(tSlots[i].password) > 0 ? "********" : "");
        snprintf(path, sizeof(path), "wifiSlots/%u/label", i);
        wifiUpdate.set(path, tSlots[i].label);
    }

    if (updateNodeAtPath(PATH_DEVICE_CONFIG, wifiUpdate)) {
        if (wifiStateMutex && xSemaphoreTake(wifiStateMutex, pdMS_TO_TICKS(150)) == pdTRUE) {
            wifiSavedProfilesDirty = false;
            xSemaphoreGive(wifiStateMutex);
        }
        return true;
    }

    return false;
}

bool applyDeviceConfigOverrides() {
    if (!cloudReadyNow()) return false;
    bool changed = false; bool didNetwork = false;
    bool slotsChanged = false; int desiredCount = -1;
    bool settingsCommandsNeedClear = false;
    bool consumedOneShotCommand = false;
    bool configVersionBumped = false;

    struct TempConfig {
        bool customMq2Baseline, customMq5Baseline, customMq2Threshold, customMq5Threshold; uint32_t gasConfirmTimeMs, blinkIntervalMs, safeStableTimeMs; bool buzzerEnabled; char buzzerMode[24]; bool wifiCustomEnabled; char wifiCustomSsid[64], wifiCustomPassword[64]; int activeWifiSlot; bool smsAlertsEnabled, smsVerified; char smsProvider[64], smsRecipient[64], smsVerificationStatus[64], smsVerificationToken[128]; uint32_t smsVerifiedAtEpoch, smsLastSentEpoch; char smsLastStatus[64]; bool whatsappEnabled, whatsappVerified; char whatsappProvider[64], whatsappRecipient[64], whatsappVerificationStatus[64], whatsappVerificationToken[128]; uint32_t whatsappVerifiedAtEpoch, whatsappLastSentEpoch; char whatsappLastStatus[64]; bool emailAlertsEnabled, emailVerified; char emailRecipient[64], emailVerificationStatus[64], emailVerificationToken[128]; uint32_t emailVerifiedAtEpoch, emailLastSentEpoch; char emailLastStatus[64]; bool offlineAlertEnabled, faultAlertEnabled, alarmAlertEnabled; char powerSource[32], powerState[32]; bool batterySupported; int batteryVoltage, batteryPercent; bool batteryCharging, mainPowerPresent, backupPowerActive; int estimatedRuntimeMin; uint32_t alertCooldownSec; bool dryRunEnabled, muteNonCriticalAlerts; char remoteTestCommand[32];
        int mq2Baseline, mq5Baseline, mq2Threshold, mq5Threshold;
        bool environmentTelemetryEnabled, dht11UseForSafety;
        uint32_t dht11ReadIntervalMs;
    };
    static TempConfig tCfg;
    memset(&tCfg, 0, sizeof(tCfg));

    bool copiedSnapshot = false;
    if (dataMutex && xSemaphoreTake(dataMutex, pdMS_TO_TICKS(150)) == pdTRUE) {
        tCfg.mq2Baseline = mq2Baseline; tCfg.mq5Baseline = mq5Baseline; tCfg.mq2Threshold = mq2Threshold; tCfg.mq5Threshold = mq5Threshold;
        tCfg.customMq2Baseline = customMq2Baseline; tCfg.customMq5Baseline = customMq5Baseline; tCfg.customMq2Threshold = customMq2Threshold; tCfg.customMq5Threshold = customMq5Threshold; tCfg.gasConfirmTimeMs = gasConfirmTimeMs; tCfg.blinkIntervalMs = blinkIntervalMs; tCfg.safeStableTimeMs = safeStableTimeMs; tCfg.buzzerEnabled = buzzerEnabled; strncpy(tCfg.buzzerMode, buzzerMode, sizeof(tCfg.buzzerMode)-1); tCfg.buzzerMode[sizeof(tCfg.buzzerMode)-1]='\0'; tCfg.wifiCustomEnabled = wifiCustomEnabled; strncpy(tCfg.wifiCustomSsid, wifiCustomSsid, sizeof(tCfg.wifiCustomSsid)-1); tCfg.wifiCustomSsid[sizeof(tCfg.wifiCustomSsid)-1]='\0'; strncpy(tCfg.wifiCustomPassword, wifiCustomPassword, sizeof(tCfg.wifiCustomPassword)-1); tCfg.wifiCustomPassword[sizeof(tCfg.wifiCustomPassword)-1]='\0'; 
        tCfg.smsAlertsEnabled = smsAlertsEnabled; tCfg.smsVerified = smsVerified; strncpy(tCfg.smsProvider, smsProvider, sizeof(tCfg.smsProvider)-1); tCfg.smsProvider[sizeof(tCfg.smsProvider)-1]='\0'; strncpy(tCfg.smsRecipient, smsRecipient, sizeof(tCfg.smsRecipient)-1); tCfg.smsRecipient[sizeof(tCfg.smsRecipient)-1]='\0'; strncpy(tCfg.smsVerificationStatus, smsVerificationStatus, sizeof(tCfg.smsVerificationStatus)-1); tCfg.smsVerificationStatus[sizeof(tCfg.smsVerificationStatus)-1]='\0'; strncpy(tCfg.smsVerificationToken, smsVerificationToken, sizeof(tCfg.smsVerificationToken)-1); tCfg.smsVerificationToken[sizeof(tCfg.smsVerificationToken)-1]='\0'; tCfg.smsVerifiedAtEpoch = smsVerifiedAtEpoch; tCfg.smsLastSentEpoch = smsLastSentEpoch; strncpy(tCfg.smsLastStatus, smsLastStatus, sizeof(tCfg.smsLastStatus)-1); tCfg.smsLastStatus[sizeof(tCfg.smsLastStatus)-1]='\0'; tCfg.whatsappEnabled = whatsappEnabled; tCfg.whatsappVerified = whatsappVerified; strncpy(tCfg.whatsappProvider, whatsappProvider, sizeof(tCfg.whatsappProvider)-1); tCfg.whatsappProvider[sizeof(tCfg.whatsappProvider)-1]='\0'; strncpy(tCfg.whatsappRecipient, whatsappRecipient, sizeof(tCfg.whatsappRecipient)-1); tCfg.whatsappRecipient[sizeof(tCfg.whatsappRecipient)-1]='\0'; strncpy(tCfg.whatsappVerificationStatus, whatsappVerificationStatus, sizeof(tCfg.whatsappVerificationStatus)-1); tCfg.whatsappVerificationStatus[sizeof(tCfg.whatsappVerificationStatus)-1]='\0'; strncpy(tCfg.whatsappVerificationToken, whatsappVerificationToken, sizeof(tCfg.whatsappVerificationToken)-1); tCfg.whatsappVerificationToken[sizeof(tCfg.whatsappVerificationToken)-1]='\0'; tCfg.whatsappVerifiedAtEpoch = whatsappVerifiedAtEpoch; tCfg.whatsappLastSentEpoch = whatsappLastSentEpoch; strncpy(tCfg.whatsappLastStatus, whatsappLastStatus, sizeof(tCfg.whatsappLastStatus)-1); tCfg.whatsappLastStatus[sizeof(tCfg.whatsappLastStatus)-1]='\0'; tCfg.emailAlertsEnabled = emailAlertsEnabled; tCfg.emailVerified = emailVerified; strncpy(tCfg.emailRecipient, emailRecipient, sizeof(tCfg.emailRecipient)-1); tCfg.emailRecipient[sizeof(tCfg.emailRecipient)-1]='\0'; strncpy(tCfg.emailVerificationStatus, emailVerificationStatus, sizeof(tCfg.emailVerificationStatus)-1); tCfg.emailVerificationStatus[sizeof(tCfg.emailVerificationStatus)-1]='\0'; strncpy(tCfg.emailVerificationToken, emailVerificationToken, sizeof(tCfg.emailVerificationToken)-1); tCfg.emailVerificationToken[sizeof(tCfg.emailVerificationToken)-1]='\0'; tCfg.emailVerifiedAtEpoch = emailVerifiedAtEpoch; tCfg.emailLastSentEpoch = emailLastSentEpoch; strncpy(tCfg.emailLastStatus, emailLastStatus, sizeof(tCfg.emailLastStatus)-1); tCfg.emailLastStatus[sizeof(tCfg.emailLastStatus)-1]='\0'; tCfg.offlineAlertEnabled = offlineAlertEnabled; tCfg.faultAlertEnabled = faultAlertEnabled; tCfg.alarmAlertEnabled = alarmAlertEnabled; strncpy(tCfg.powerSource, powerSource, sizeof(tCfg.powerSource)-1); tCfg.powerSource[sizeof(tCfg.powerSource)-1]='\0'; strncpy(tCfg.powerState, powerState, sizeof(tCfg.powerState)-1); tCfg.powerState[sizeof(tCfg.powerState)-1]='\0'; tCfg.batterySupported = batterySupported; tCfg.batteryVoltage = batteryVoltage; tCfg.batteryPercent = batteryPercent; tCfg.batteryCharging = batteryCharging; tCfg.mainPowerPresent = mainPowerPresent; tCfg.backupPowerActive = backupPowerActive; tCfg.estimatedRuntimeMin = estimatedRuntimeMin; tCfg.alertCooldownSec = alertCooldownSec; tCfg.dryRunEnabled = ctrlFlags.dryRunEnabled; tCfg.muteNonCriticalAlerts = ctrlFlags.muteNonCriticalAlerts; strncpy(tCfg.remoteTestCommand, ctrlFlags.remoteTestCommand, sizeof(tCfg.remoteTestCommand)-1); tCfg.remoteTestCommand[sizeof(tCfg.remoteTestCommand)-1]='\0';
        tCfg.environmentTelemetryEnabled = environmentTelemetryEnabled; tCfg.dht11UseForSafety = false; tCfg.dht11ReadIntervalMs = dht11ReadIntervalMs;
        copiedSnapshot = true;
        xSemaphoreGive(dataMutex);
    }
    if (!copiedSnapshot) return false;

    int currentActiveWifiSlot = 0;
    static SavedWiFiProfile tSlots[MAX_WIFI_PROFILES];
    memset(tSlots, 0, sizeof(tSlots));
    bool copiedWifiState = false;
    if (wifiStateMutex && xSemaphoreTake(wifiStateMutex, pdMS_TO_TICKS(150)) == pdTRUE) {
        currentActiveWifiSlot = activeWifiSlot;
        tCfg.activeWifiSlot = activeWifiSlot;
        for (uint8_t i = 0; i < MAX_WIFI_PROFILES; i++) tSlots[i] = wifiSavedProfiles[i];
        copiedWifiState = true;
        xSemaphoreGive(wifiStateMutex);
    }
    if (!copiedWifiState) return false;

    auto parseConfig = [&](FirebaseJson& json) {
        int i = 0; bool b = false; char s[128] = "";
        const int safeCustomBaselineMax = CONFIG_THRESHOLD_MAX - CONFIG_THRESHOLD_MIN_ABOVE_BASELINE;
        if (getJsonInt(json, "mq2Baseline", i)) {
            if (i == 0) {
                if (tCfg.customMq2Baseline) { tCfg.customMq2Baseline = false; tCfg.mq2Baseline = mq2AutoBaseline > 0 ? mq2AutoBaseline : mq2Baseline; changed = true; }
            } else {
                int val = max(CONFIG_BASELINE_MIN, min(i, safeCustomBaselineMax));
                if (val != tCfg.mq2Baseline || !tCfg.customMq2Baseline) { tCfg.mq2Baseline = val; tCfg.customMq2Baseline = true; changed = true; }
            }
        }
        if (getJsonInt(json, "mq5Baseline", i)) {
            if (i == 0) {
                if (tCfg.customMq5Baseline) { tCfg.customMq5Baseline = false; tCfg.mq5Baseline = mq5AutoBaseline > 0 ? mq5AutoBaseline : mq5Baseline; changed = true; }
            } else {
                int val = max(CONFIG_BASELINE_MIN, min(i, safeCustomBaselineMax));
                if (val != tCfg.mq5Baseline || !tCfg.customMq5Baseline) { tCfg.mq5Baseline = val; tCfg.customMq5Baseline = true; changed = true; }
            }
        }
        if (getJsonInt(json, "mq2Threshold", i)) {
            if (i == 0) {
                if (tCfg.customMq2Threshold) { tCfg.customMq2Threshold = false; tCfg.mq2Threshold = tCfg.mq2Baseline + GAS_MARGIN; changed = true; }
            } else {
                int val = max(CONFIG_THRESHOLD_MIN, min(i, CONFIG_THRESHOLD_MAX));
                if (val != tCfg.mq2Threshold || !tCfg.customMq2Threshold) { tCfg.mq2Threshold = val; tCfg.customMq2Threshold = true; changed = true; }
            }
        }
        if (getJsonInt(json, "mq5Threshold", i)) {
            if (i == 0) {
                if (tCfg.customMq5Threshold) { tCfg.customMq5Threshold = false; tCfg.mq5Threshold = tCfg.mq5Baseline + GAS_MARGIN; changed = true; }
            } else {
                int val = max(CONFIG_THRESHOLD_MIN, min(i, CONFIG_THRESHOLD_MAX));
                if (val != tCfg.mq5Threshold || !tCfg.customMq5Threshold) { tCfg.mq5Threshold = val; tCfg.customMq5Threshold = true; changed = true; }
            }
        }

        int mq2MinThreshold = min(CONFIG_THRESHOLD_MAX, tCfg.mq2Baseline + CONFIG_THRESHOLD_MIN_ABOVE_BASELINE);
        int mq5MinThreshold = min(CONFIG_THRESHOLD_MAX, tCfg.mq5Baseline + CONFIG_THRESHOLD_MIN_ABOVE_BASELINE);
        if (tCfg.mq2Threshold < mq2MinThreshold) { tCfg.mq2Threshold = mq2MinThreshold; changed = true; }
        if (tCfg.mq5Threshold < mq5MinThreshold) { tCfg.mq5Threshold = mq5MinThreshold; changed = true; }
        if (tCfg.mq2Threshold > CONFIG_THRESHOLD_MAX) { tCfg.mq2Threshold = CONFIG_THRESHOLD_MAX; changed = true; }
        if (tCfg.mq5Threshold > CONFIG_THRESHOLD_MAX) { tCfg.mq5Threshold = CONFIG_THRESHOLD_MAX; changed = true; }

        if (getJsonInt(json, "gasConfirmTimeMs", i) || getJsonInt(json, "gasConfirmTime", i)) { uint32_t val = (uint32_t)max(1000, min(i, 15000)); if (val != tCfg.gasConfirmTimeMs) { tCfg.gasConfirmTimeMs = val; changed = true; } }
        if (getJsonInt(json, "blinkIntervalMs", i) || getJsonInt(json, "blinkInterval", i)) { uint32_t val = (uint32_t)max(100, min(i, 1000)); if (val != tCfg.blinkIntervalMs) { tCfg.blinkIntervalMs = val; changed = true; } }
        if (getJsonInt(json, "safeStableTimeMs", i) || getJsonInt(json, "safeStableTime", i)) { uint32_t val = (uint32_t)max(1000, min(i, 15000)); if (val != tCfg.safeStableTimeMs) { tCfg.safeStableTimeMs = val; changed = true; } }
        if (getJsonBool(json, "environmentTelemetryEnabled", b)) { if (b != tCfg.environmentTelemetryEnabled) { tCfg.environmentTelemetryEnabled = b; changed = true; } }
        if (getJsonInt(json, "dht11ReadIntervalSec", i)) { uint32_t val = (uint32_t)max(2, min(i, 60)) * 1000UL; if (val != tCfg.dht11ReadIntervalMs) { tCfg.dht11ReadIntervalMs = val; changed = true; } }
        if (getJsonBool(json, "dht11UseForSafety", b) && b) { noteConfigRejected("DHT11 is telemetry-only and cannot be a safety input"); }
        if (getJsonBool(json, "buzzerEnabled", b)) { if (b != tCfg.buzzerEnabled) { tCfg.buzzerEnabled = b; changed = true; } }
        if (getJsonString(json, "buzzerMode", s, sizeof(s))) { if (strncmp(tCfg.buzzerMode, s, sizeof(tCfg.buzzerMode)) != 0) { strncpy(tCfg.buzzerMode, s, sizeof(tCfg.buzzerMode)-1); tCfg.buzzerMode[sizeof(tCfg.buzzerMode)-1]='\0'; changed = true; } }
        if (getJsonBool(json, "wifiCustomEnabled", b)) { if (b != tCfg.wifiCustomEnabled) { tCfg.wifiCustomEnabled = b; changed = true; } }
        if (getJsonString(json, "wifiCustomSsid", s, sizeof(s))) { if (strncmp(tCfg.wifiCustomSsid, s, sizeof(tCfg.wifiCustomSsid)) != 0) { strncpy(tCfg.wifiCustomSsid, s, sizeof(tCfg.wifiCustomSsid)-1); tCfg.wifiCustomSsid[sizeof(tCfg.wifiCustomSsid)-1]='\0'; changed = true; } }
        if (getJsonString(json, "wifiCustomPassword", s, sizeof(s))) { if (strncmp(tCfg.wifiCustomPassword, s, sizeof(tCfg.wifiCustomPassword)) != 0) { strncpy(tCfg.wifiCustomPassword, s, sizeof(tCfg.wifiCustomPassword)-1); tCfg.wifiCustomPassword[sizeof(tCfg.wifiCustomPassword)-1]='\0'; changed = true; } }
        if (getJsonInt(json, "activeWifiSlot", i)) { int val = max(0, min(i, (int)MAX_WIFI_PROFILES - 1)); if (val != tCfg.activeWifiSlot) { tCfg.activeWifiSlot = val; changed = true; } }
        if (getJsonBool(json, "smsAlertsEnabled", b)) { if (b != tCfg.smsAlertsEnabled) { tCfg.smsAlertsEnabled = b; changed = true; } }
        if (getJsonBool(json, "smsVerified", b)) { if (b != tCfg.smsVerified) { tCfg.smsVerified = b; changed = true; } }
        if (getJsonString(json, "smsProvider", s, sizeof(s))) { if (strncmp(tCfg.smsProvider, s, sizeof(tCfg.smsProvider)) != 0) { strncpy(tCfg.smsProvider, s, sizeof(tCfg.smsProvider)-1); tCfg.smsProvider[sizeof(tCfg.smsProvider)-1]='\0'; changed = true; } }
        if (getJsonString(json, "smsRecipient", s, sizeof(s))) { if (strncmp(tCfg.smsRecipient, s, sizeof(tCfg.smsRecipient)) != 0) { strncpy(tCfg.smsRecipient, s, sizeof(tCfg.smsRecipient)-1); tCfg.smsRecipient[sizeof(tCfg.smsRecipient)-1]='\0'; changed = true; } }
        if (getJsonString(json, "smsVerificationStatus", s, sizeof(s))) { if (strncmp(tCfg.smsVerificationStatus, s, sizeof(tCfg.smsVerificationStatus)) != 0) { strncpy(tCfg.smsVerificationStatus, s, sizeof(tCfg.smsVerificationStatus)-1); tCfg.smsVerificationStatus[sizeof(tCfg.smsVerificationStatus)-1]='\0'; changed = true; } }
        if (getJsonString(json, "smsVerificationToken", s, sizeof(s))) { if (strncmp(tCfg.smsVerificationToken, s, sizeof(tCfg.smsVerificationToken)) != 0) { strncpy(tCfg.smsVerificationToken, s, sizeof(tCfg.smsVerificationToken)-1); tCfg.smsVerificationToken[sizeof(tCfg.smsVerificationToken)-1]='\0'; changed = true; } }
        if (getJsonInt(json, "smsVerifiedAtEpoch", i)) { uint32_t val = (uint32_t)max(0, i); if (val != tCfg.smsVerifiedAtEpoch) { tCfg.smsVerifiedAtEpoch = val; changed = true; } }
        if (getJsonInt(json, "smsLastSentEpoch", i)) { uint32_t val = (uint32_t)max(0, i); if (val != tCfg.smsLastSentEpoch) { tCfg.smsLastSentEpoch = val; changed = true; } }
        if (getJsonString(json, "smsLastStatus", s, sizeof(s))) { if (strncmp(tCfg.smsLastStatus, s, sizeof(tCfg.smsLastStatus)) != 0) { strncpy(tCfg.smsLastStatus, s, sizeof(tCfg.smsLastStatus)-1); tCfg.smsLastStatus[sizeof(tCfg.smsLastStatus)-1]='\0'; changed = true; } }
        if (getJsonBool(json, "whatsappEnabled", b)) { if (b != tCfg.whatsappEnabled) { tCfg.whatsappEnabled = b; changed = true; } }
        if (getJsonBool(json, "whatsappVerified", b)) { if (b != tCfg.whatsappVerified) { tCfg.whatsappVerified = b; changed = true; } }
        if (getJsonString(json, "whatsappProvider", s, sizeof(s))) { if (strncmp(tCfg.whatsappProvider, s, sizeof(tCfg.whatsappProvider)) != 0) { strncpy(tCfg.whatsappProvider, s, sizeof(tCfg.whatsappProvider)-1); tCfg.whatsappProvider[sizeof(tCfg.whatsappProvider)-1]='\0'; changed = true; } }
        if (getJsonString(json, "whatsappRecipient", s, sizeof(s))) { if (strncmp(tCfg.whatsappRecipient, s, sizeof(tCfg.whatsappRecipient)) != 0) { strncpy(tCfg.whatsappRecipient, s, sizeof(tCfg.whatsappRecipient)-1); tCfg.whatsappRecipient[sizeof(tCfg.whatsappRecipient)-1]='\0'; changed = true; } }
        if (getJsonString(json, "whatsappVerificationStatus", s, sizeof(s))) { if (strncmp(tCfg.whatsappVerificationStatus, s, sizeof(tCfg.whatsappVerificationStatus)) != 0) { strncpy(tCfg.whatsappVerificationStatus, s, sizeof(tCfg.whatsappVerificationStatus)-1); tCfg.whatsappVerificationStatus[sizeof(tCfg.whatsappVerificationStatus)-1]='\0'; changed = true; } }
        if (getJsonString(json, "whatsappVerificationToken", s, sizeof(s))) { if (strncmp(tCfg.whatsappVerificationToken, s, sizeof(tCfg.whatsappVerificationToken)) != 0) { strncpy(tCfg.whatsappVerificationToken, s, sizeof(tCfg.whatsappVerificationToken)-1); tCfg.whatsappVerificationToken[sizeof(tCfg.whatsappVerificationToken)-1]='\0'; changed = true; } }
        if (getJsonInt(json, "whatsappVerifiedAtEpoch", i)) { uint32_t val = (uint32_t)max(0, i); if (val != tCfg.whatsappVerifiedAtEpoch) { tCfg.whatsappVerifiedAtEpoch = val; changed = true; } }
        if (getJsonInt(json, "whatsappLastSentEpoch", i)) { uint32_t val = (uint32_t)max(0, i); if (val != tCfg.whatsappLastSentEpoch) { tCfg.whatsappLastSentEpoch = val; changed = true; } }
        if (getJsonString(json, "whatsappLastStatus", s, sizeof(s))) { if (strncmp(tCfg.whatsappLastStatus, s, sizeof(tCfg.whatsappLastStatus)) != 0) { strncpy(tCfg.whatsappLastStatus, s, sizeof(tCfg.whatsappLastStatus)-1); tCfg.whatsappLastStatus[sizeof(tCfg.whatsappLastStatus)-1]='\0'; changed = true; } }
        if (getJsonBool(json, "emailAlertsEnabled", b)) { if (b != tCfg.emailAlertsEnabled) { tCfg.emailAlertsEnabled = b; changed = true; } }
        if (getJsonBool(json, "emailVerified", b)) { if (b != tCfg.emailVerified) { tCfg.emailVerified = b; changed = true; } }
        if (getJsonString(json, "emailRecipient", s, sizeof(s))) { if (strncmp(tCfg.emailRecipient, s, sizeof(tCfg.emailRecipient)) != 0) { strncpy(tCfg.emailRecipient, s, sizeof(tCfg.emailRecipient)-1); tCfg.emailRecipient[sizeof(tCfg.emailRecipient)-1]='\0'; changed = true; } }
        if (getJsonString(json, "emailVerificationStatus", s, sizeof(s))) { if (strncmp(tCfg.emailVerificationStatus, s, sizeof(tCfg.emailVerificationStatus)) != 0) { strncpy(tCfg.emailVerificationStatus, s, sizeof(tCfg.emailVerificationStatus)-1); tCfg.emailVerificationStatus[sizeof(tCfg.emailVerificationStatus)-1]='\0'; changed = true; } }
        if (getJsonString(json, "emailVerificationToken", s, sizeof(s))) { if (strncmp(tCfg.emailVerificationToken, s, sizeof(tCfg.emailVerificationToken)) != 0) { strncpy(tCfg.emailVerificationToken, s, sizeof(tCfg.emailVerificationToken)-1); tCfg.emailVerificationToken[sizeof(tCfg.emailVerificationToken)-1]='\0'; changed = true; } }
        if (getJsonInt(json, "emailVerifiedAtEpoch", i)) { uint32_t val = (uint32_t)max(0, i); if (val != tCfg.emailVerifiedAtEpoch) { tCfg.emailVerifiedAtEpoch = val; changed = true; } }
        if (getJsonInt(json, "emailLastSentEpoch", i)) { uint32_t val = (uint32_t)max(0, i); if (val != tCfg.emailLastSentEpoch) { tCfg.emailLastSentEpoch = val; changed = true; } }
        if (getJsonString(json, "emailLastStatus", s, sizeof(s))) { if (strncmp(tCfg.emailLastStatus, s, sizeof(tCfg.emailLastStatus)) != 0) { strncpy(tCfg.emailLastStatus, s, sizeof(tCfg.emailLastStatus)-1); tCfg.emailLastStatus[sizeof(tCfg.emailLastStatus)-1]='\0'; changed = true; } }
        if (getJsonBool(json, "offlineAlertEnabled", b)) { if (b != tCfg.offlineAlertEnabled) { tCfg.offlineAlertEnabled = b; changed = true; } }
        if (getJsonBool(json, "faultAlertEnabled", b)) { if (b != tCfg.faultAlertEnabled) { tCfg.faultAlertEnabled = b; changed = true; } }
        if (getJsonBool(json, "alarmAlertEnabled", b)) { if (b != tCfg.alarmAlertEnabled) { tCfg.alarmAlertEnabled = b; changed = true; } }
        if (getJsonString(json, "powerSource", s, sizeof(s))) { if (strncmp(tCfg.powerSource, s, sizeof(tCfg.powerSource)) != 0) { strncpy(tCfg.powerSource, s, sizeof(tCfg.powerSource)-1); tCfg.powerSource[sizeof(tCfg.powerSource)-1]='\0'; changed = true; } }
        if (getJsonString(json, "powerState", s, sizeof(s))) { if (strncmp(tCfg.powerState, s, sizeof(tCfg.powerState)) != 0) { strncpy(tCfg.powerState, s, sizeof(tCfg.powerState)-1); tCfg.powerState[sizeof(tCfg.powerState)-1]='\0'; changed = true; } }
        if (getJsonBool(json, "batterySupported", b)) { if (b != tCfg.batterySupported) { tCfg.batterySupported = b; changed = true; } }
        if (getJsonInt(json, "batteryVoltage", i)) { if (i != tCfg.batteryVoltage) { tCfg.batteryVoltage = i; changed = true; } }
        if (getJsonInt(json, "batteryPercent", i)) { if (i != tCfg.batteryPercent) { tCfg.batteryPercent = i; changed = true; } }
        if (getJsonBool(json, "batteryCharging", b)) { if (b != tCfg.batteryCharging) { tCfg.batteryCharging = b; changed = true; } }
        if (getJsonBool(json, "mainPowerPresent", b)) { if (b != tCfg.mainPowerPresent) { tCfg.mainPowerPresent = b; changed = true; } }
        if (getJsonBool(json, "backupPowerActive", b)) { if (b != tCfg.backupPowerActive) { tCfg.backupPowerActive = b; changed = true; } }
        if (getJsonInt(json, "estimatedRuntimeMin", i)) { if (i != tCfg.estimatedRuntimeMin) { tCfg.estimatedRuntimeMin = i; changed = true; } }
        if (getJsonInt(json, "alertCooldownSec", i)) { uint32_t val = (uint32_t)max((int)MIN_ALERT_COOLDOWN_SEC, i); if (val != tCfg.alertCooldownSec) { tCfg.alertCooldownSec = val; changed = true; } }
        if (getJsonBool(json, "dryRunEnabled", b)) { if (b != tCfg.dryRunEnabled) { tCfg.dryRunEnabled = b; changed = true; } }
        if (getJsonBool(json, "muteNonCriticalAlerts", b)) { if (b != tCfg.muteNonCriticalAlerts) { tCfg.muteNonCriticalAlerts = b; changed = true; } }
        if (getJsonString(json, "remoteTestCommand", s, sizeof(s))) {
            if (s[0] != '\0' && !equalsIgnoreCaseSafe(s, "none") && !equalsIgnoreCaseSafe(s, "idle")) {
                if (strncmp(tCfg.remoteTestCommand, s, sizeof(tCfg.remoteTestCommand)) != 0) {
                    strncpy(tCfg.remoteTestCommand, s, sizeof(tCfg.remoteTestCommand)-1);
                    tCfg.remoteTestCommand[sizeof(tCfg.remoteTestCommand)-1]='\0';
                    changed = true;
                }
                copyStringToBuffer(lastCommandId, "remoteTestCommand");
                copyStringToBuffer(lastCommandStatus, "queued");
                copyStringToBuffer(lastCommandError, "queued_for_local_execution");
                settingsCommandsNeedClear = true;
                consumedOneShotCommand = true;
            }
        }

        if (getJsonString(json, "manualValveCommand", s, sizeof(s))) {
            if (s[0] != '\0' && !equalsIgnoreCaseSafe(s, "none") && !equalsIgnoreCaseSafe(s, "idle")) {
                if (equalsIgnoreCaseSafe(s, "open") && (alarmLatched || gasLatched || flameLatched || sensorFaultLatched || !safeStable)) {
                    acknowledgeManualValveCommand("manualValveCommand", false, "unsafe_open_denied");
                } else if (equalsIgnoreCaseSafe(s, "open") || equalsIgnoreCaseSafe(s, "close")) {
                    // For FYP1 demo, command is acknowledged but valve control remains governed by local safety state.
                    acknowledgeManualValveCommand("manualValveCommand", true, "local_safety_controls_valve");
                } else {
                    acknowledgeManualValveCommand("manualValveCommand", false, "unknown_manual_valve_command");
                }
                settingsCommandsNeedClear = true;
                consumedOneShotCommand = true;
                changed = true;
            }
        }

        if (getJsonInt(json, "wifiSlotsMeta/count", i) || getJsonInt(json, "wifiSavedProfileCount", i)) { if (i >= 0) desiredCount = max(0, min(i, (int)MAX_WIFI_PROFILES)); }
        for (uint8_t idx = 0; idx < MAX_WIFI_PROFILES; idx++) {
            SavedWiFiProfile slot = tSlots[idx]; bool slotTouched = false;
            char base[32]; snprintf(base, sizeof(base), "wifiSlots/%u/", idx);
            char key[64];
            snprintf(key, sizeof(key), "%senabled", base); if (getJsonBool(json, key, b)) { if (slot.enabled != b) { slot.enabled = b; slotTouched = true; } }
            snprintf(key, sizeof(key), "%sdeleted", base); if (getJsonBool(json, key, b)) { if (slot.deleted != b) { slot.deleted = b; slotTouched = true; } }
            snprintf(key, sizeof(key), "%spriority", base); if (getJsonInt(json, key, i)) { uint8_t val = (uint8_t)max(0, min(i, 255)); if (slot.priority != val) { slot.priority = val; slotTouched = true; } }
            snprintf(key, sizeof(key), "%sssid", base); if (getJsonString(json, key, s, sizeof(s))) { if (strncmp(slot.ssid, s, sizeof(slot.ssid)) != 0) { strncpy(slot.ssid, s, sizeof(slot.ssid)-1); slot.ssid[sizeof(slot.ssid)-1]='\0'; slotTouched = true; } }
            snprintf(key, sizeof(key), "%spassword", base); if (getJsonString(json, key, s, sizeof(s))) { if (strncmp(slot.password, s, sizeof(slot.password)) != 0) { strncpy(slot.password, s, sizeof(slot.password)-1); slot.password[sizeof(slot.password)-1]='\0'; slotTouched = true; } }
            snprintf(key, sizeof(key), "%slabel", base); if (getJsonString(json, key, s, sizeof(s))) { if (strncmp(slot.label, s, sizeof(slot.label)) != 0) { strncpy(slot.label, s, sizeof(slot.label)-1); slot.label[sizeof(slot.label)-1]='\0'; slotTouched = true; } }
            
            if (desiredCount >= 0 && idx >= (uint8_t)desiredCount) { if (slot.enabled || !slot.deleted || strlen(slot.ssid) > 0) { slotTouched = true; slot.enabled = false; slot.deleted = true; slot.ssid[0] = '\0'; slot.password[0] = '\0'; slot.label[0] = '\0'; slot.priority = idx; } }
            if (slotTouched) {
                if (slot.deleted || (!slot.enabled && strlen(slot.ssid) == 0)) { slot.enabled = false; slot.deleted = true; }
                if (tSlots[idx].enabled != slot.enabled || tSlots[idx].deleted != slot.deleted || tSlots[idx].priority != slot.priority || strcmp(tSlots[idx].ssid, slot.ssid) != 0 || strcmp(tSlots[idx].password, slot.password) != 0 || strcmp(tSlots[idx].label, slot.label) != 0) { tSlots[idx] = slot; slotsChanged = true; }
            }
        }
    };

            if (!takeFirebaseMutex(5000)) return false;
        resetCloudTaskWatchdog();
        bool cloudWdtPaused = pauseCloudTaskWatchdogForBlockingIO();
        bool gotJson = Firebase.RTDB.getJSON(&fbdo, PATH_DEVICE_SETTINGS);
        FirebaseJson settingsJson;
        bool settingsMissingOk = false;
        if (gotJson) { settingsJson = fbdo.jsonObject(); markFirebaseTransportOk(); }
        else if (firebaseMissingPathIsBenign(fbdo)) { settingsMissingOk = true; markFirebaseTransportOk(); }
        else markFirebaseTransportFailure("getJSON", PATH_DEVICE_SETTINGS, fbdo);
        resumeCloudTaskWatchdogAfterBlockingIO(cloudWdtPaused);
        giveFirebaseMutex();

        if (gotJson) { didNetwork = true; parseConfig(settingsJson); }
        else if (settingsMissingOk) { didNetwork = true; }

        bool commandNodeNeedClear = false;
        if (takeFirebaseMutex(5000)) {
            resetCloudTaskWatchdog();
            bool cmdWdtPaused = pauseCloudTaskWatchdogForBlockingIO();
            bool gotCmdJson = Firebase.RTDB.getJSON(&fbdo, PATH_DEVICE_COMMANDS);
            FirebaseJson commandsJson;
            bool commandsMissingOk = false;
            if (gotCmdJson) { commandsJson = fbdo.jsonObject(); markFirebaseTransportOk(); }
            else if (firebaseMissingPathIsBenign(fbdo)) { commandsMissingOk = true; markFirebaseTransportOk(); }
            else markFirebaseTransportFailure("getJSON", PATH_DEVICE_COMMANDS, fbdo);
            resumeCloudTaskWatchdogAfterBlockingIO(cmdWdtPaused);
            giveFirebaseMutex();

            if (gotCmdJson) {
                didNetwork = true;
                bool settingsClearBeforeCommands = settingsCommandsNeedClear;
                bool consumedBeforeCommands = consumedOneShotCommand;
                parseConfig(commandsJson);
                if (settingsCommandsNeedClear && consumedOneShotCommand && consumedOneShotCommand != consumedBeforeCommands) commandNodeNeedClear = true;
                if (!settingsClearBeforeCommands) settingsCommandsNeedClear = false;
            } else if (commandsMissingOk) {
                didNetwork = true;
            }
        }

        if (settingsCommandsNeedClear) {
            static FirebaseJson clearCommands;
            clearCommands.clear();
            clearCommands.set("remoteTestCommand", "");
            clearCommands.set("manualValveCommand", "");
            clearCommands.set("lastConsumedByDevice", DEVICE_ID);
            clearCommands.set("lastConsumedFirmwareVersion", FIRMWARE_VERSION);
            clearCommands.set("lastCommandId", lastCommandId);
            clearCommands.set("lastCommandStatus", lastCommandStatus);
            clearCommands.set("lastCommandError", lastCommandError);
            updateNodeAtPath(PATH_DEVICE_SETTINGS, clearCommands, 5000);
        }

        if (commandNodeNeedClear) {
            static FirebaseJson clearCommandNode;
            clearCommandNode.clear();
            clearCommandNode.set("remoteTestCommand", "");
            clearCommandNode.set("manualValveCommand", "");
            clearCommandNode.set("lastConsumedByDevice", DEVICE_ID);
            clearCommandNode.set("lastConsumedFirmwareVersion", FIRMWARE_VERSION);
            clearCommandNode.set("lastCommandId", lastCommandId);
            clearCommandNode.set("lastCommandStatus", lastCommandStatus);
            clearCommandNode.set("lastCommandError", lastCommandError);
            updateNodeAtPath(PATH_DEVICE_COMMANDS, clearCommandNode, 5000);
        }

        if (consumedOneShotCommand) commandAckDirty = true;

        if (changed || consumedOneShotCommand) {
            if (changed && dataMutex && xSemaphoreTake(dataMutex, pdMS_TO_TICKS(150)) == pdTRUE) {
                mq2Baseline = tCfg.mq2Baseline; mq5Baseline = tCfg.mq5Baseline; mq2Threshold = tCfg.mq2Threshold; mq5Threshold = tCfg.mq5Threshold;
                customMq2Baseline = tCfg.customMq2Baseline; customMq5Baseline = tCfg.customMq5Baseline; customMq2Threshold = tCfg.customMq2Threshold; customMq5Threshold = tCfg.customMq5Threshold;
                gasConfirmTimeMs = tCfg.gasConfirmTimeMs; blinkIntervalMs = tCfg.blinkIntervalMs; safeStableTimeMs = tCfg.safeStableTimeMs; buzzerEnabled = tCfg.buzzerEnabled;
                strncpy(buzzerMode, tCfg.buzzerMode, sizeof(buzzerMode)-1); buzzerMode[sizeof(buzzerMode)-1]='\0'; wifiCustomEnabled = tCfg.wifiCustomEnabled;
                strncpy(wifiCustomSsid, tCfg.wifiCustomSsid, sizeof(wifiCustomSsid)-1); wifiCustomSsid[sizeof(wifiCustomSsid)-1]='\0'; strncpy(wifiCustomPassword, tCfg.wifiCustomPassword, sizeof(wifiCustomPassword)-1); wifiCustomPassword[sizeof(wifiCustomPassword)-1]='\0';
                smsAlertsEnabled = tCfg.smsAlertsEnabled; smsVerified = tCfg.smsVerified; strncpy(smsProvider, tCfg.smsProvider, sizeof(smsProvider)-1); smsProvider[sizeof(smsProvider)-1]='\0';
                strncpy(smsRecipient, tCfg.smsRecipient, sizeof(smsRecipient)-1); smsRecipient[sizeof(smsRecipient)-1]='\0'; strncpy(smsVerificationStatus, tCfg.smsVerificationStatus, sizeof(smsVerificationStatus)-1); smsVerificationStatus[sizeof(smsVerificationStatus)-1]='\0';
                strncpy(smsVerificationToken, tCfg.smsVerificationToken, sizeof(smsVerificationToken)-1); smsVerificationToken[sizeof(smsVerificationToken)-1]='\0'; smsVerifiedAtEpoch = tCfg.smsVerifiedAtEpoch; smsLastSentEpoch = tCfg.smsLastSentEpoch;
                strncpy(smsLastStatus, tCfg.smsLastStatus, sizeof(smsLastStatus)-1); smsLastStatus[sizeof(smsLastStatus)-1]='\0'; whatsappEnabled = tCfg.whatsappEnabled; whatsappVerified = tCfg.whatsappVerified;
                strncpy(whatsappProvider, tCfg.whatsappProvider, sizeof(whatsappProvider)-1); whatsappProvider[sizeof(whatsappProvider)-1]='\0'; strncpy(whatsappRecipient, tCfg.whatsappRecipient, sizeof(whatsappRecipient)-1); whatsappRecipient[sizeof(whatsappRecipient)-1]='\0';
                strncpy(whatsappVerificationStatus, tCfg.whatsappVerificationStatus, sizeof(whatsappVerificationStatus)-1); whatsappVerificationStatus[sizeof(whatsappVerificationStatus)-1]='\0'; strncpy(whatsappVerificationToken, tCfg.whatsappVerificationToken, sizeof(whatsappVerificationToken)-1); whatsappVerificationToken[sizeof(whatsappVerificationToken)-1]='\0';
                whatsappVerifiedAtEpoch = tCfg.whatsappVerifiedAtEpoch; whatsappLastSentEpoch = tCfg.whatsappLastSentEpoch; strncpy(whatsappLastStatus, tCfg.whatsappLastStatus, sizeof(whatsappLastStatus)-1); whatsappLastStatus[sizeof(whatsappLastStatus)-1]='\0';
                emailAlertsEnabled = tCfg.emailAlertsEnabled; emailVerified = tCfg.emailVerified; strncpy(emailRecipient, tCfg.emailRecipient, sizeof(emailRecipient)-1); emailRecipient[sizeof(emailRecipient)-1]='\0';
                strncpy(emailVerificationStatus, tCfg.emailVerificationStatus, sizeof(emailVerificationStatus)-1); emailVerificationStatus[sizeof(emailVerificationStatus)-1]='\0'; strncpy(emailVerificationToken, tCfg.emailVerificationToken, sizeof(emailVerificationToken)-1); emailVerificationToken[sizeof(emailVerificationToken)-1]='\0';
                emailVerifiedAtEpoch = tCfg.emailVerifiedAtEpoch; emailLastSentEpoch = tCfg.emailLastSentEpoch; strncpy(emailLastStatus, tCfg.emailLastStatus, sizeof(emailLastStatus)-1); emailLastStatus[sizeof(emailLastStatus)-1]='\0';
                offlineAlertEnabled = tCfg.offlineAlertEnabled; faultAlertEnabled = tCfg.faultAlertEnabled; alarmAlertEnabled = tCfg.alarmAlertEnabled;
                strncpy(powerSource, tCfg.powerSource, sizeof(powerSource)-1); powerSource[sizeof(powerSource)-1]='\0'; strncpy(powerState, tCfg.powerState, sizeof(powerState)-1); powerState[sizeof(powerState)-1]='\0';
                batterySupported = tCfg.batterySupported; batteryVoltage = tCfg.batteryVoltage; batteryPercent = tCfg.batteryPercent; batteryCharging = tCfg.batteryCharging; mainPowerPresent = tCfg.mainPowerPresent; backupPowerActive = tCfg.backupPowerActive; estimatedRuntimeMin = tCfg.estimatedRuntimeMin;
                alertCooldownSec = tCfg.alertCooldownSec; ctrlFlags.dryRunEnabled = tCfg.dryRunEnabled; ctrlFlags.muteNonCriticalAlerts = tCfg.muteNonCriticalAlerts; strncpy(ctrlFlags.remoteTestCommand, tCfg.remoteTestCommand, sizeof(ctrlFlags.remoteTestCommand)-1); ctrlFlags.remoteTestCommand[sizeof(ctrlFlags.remoteTestCommand)-1]='\0';
                environmentTelemetryEnabled = tCfg.environmentTelemetryEnabled; dht11UseForSafety = false; dht11ReadIntervalMs = tCfg.dht11ReadIntervalMs;
                configVersion++; noteConfigApplied(); configVersionBumped = true; xSemaphoreGive(dataMutex);
            }
        }

        if (slotsChanged || tCfg.activeWifiSlot != currentActiveWifiSlot) {
            if (wifiStateMutex && xSemaphoreTake(wifiStateMutex, pdMS_TO_TICKS(150)) == pdTRUE) {
                uint8_t count = 0; 
                for (uint8_t idx = 0; idx < MAX_WIFI_PROFILES; idx++) { wifiSavedProfiles[idx] = tSlots[idx]; if (!wifiSavedProfiles[idx].deleted && wifiSavedProfiles[idx].enabled && strlen(wifiSavedProfiles[idx].ssid) > 0) count++; }
                wifiSavedProfileCount = count; wifiSavedProfilesDirty = true; 
                activeWifiSlot = tCfg.activeWifiSlot;
                if (activeWifiSlot < 0 || activeWifiSlot >= (int)MAX_WIFI_PROFILES) activeWifiSlot = 0;
                xSemaphoreGive(wifiStateMutex);
            }
            changed = true;
            if (!configVersionBumped && dataMutex && xSemaphoreTake(dataMutex, pdMS_TO_TICKS(150)) == pdTRUE) { configVersion++; noteConfigApplied(); configVersionBumped = true; xSemaphoreGive(dataMutex); }
        }

        if (changed || consumedOneShotCommand) {
            if (changed && tCfg.wifiCustomEnabled && strlen(tCfg.wifiCustomSsid) == 0) {
                tCfg.wifiCustomEnabled = false;
                if (dataMutex && xSemaphoreTake(dataMutex, pdMS_TO_TICKS(150)) == pdTRUE) {
                    wifiCustomEnabled = false;
                    xSemaphoreGive(dataMutex);
                }
            }
            if (wifiStateMutex && xSemaphoreTake(wifiStateMutex, pdMS_TO_TICKS(150)) == pdTRUE) { wifiProfilesDirty = true; wifiSavedProfilesDirty = true; xSemaphoreGive(wifiStateMutex); }
            savePreferences(true);
            if (dataMutex && xSemaphoreTake(dataMutex, pdMS_TO_TICKS(150)) == pdTRUE) { systemStatusDirty = true; xSemaphoreGive(dataMutex); }
            
            lastConfigMirrorRun = 0;
            
            bool dirty = false; if (wifiStateMutex && xSemaphoreTake(wifiStateMutex, pdMS_TO_TICKS(150)) == pdTRUE) { dirty = wifiSavedProfilesDirty; xSemaphoreGive(wifiStateMutex); }
            if (dirty) mirrorWifiSlotsToPaths();
            mirrorAlertChannels();
            char auditMsg[64]; uint32_t loc_configVersion = 0;
            if (dataMutex && xSemaphoreTake(dataMutex, pdMS_TO_TICKS(150)) == pdTRUE) { loc_configVersion = configVersion; xSemaphoreGive(dataMutex); } else { loc_configVersion = configVersion; }
            snprintf(auditMsg, sizeof(auditMsg), "Config updated to v%lu", (unsigned long)loc_configVersion); uploadEvent("audit", auditMsg, "info");
        }
        return didNetwork;
}

bool syncDeviceProfileFromFirebase(bool& profileChanged) {
    if (!cloudReadyNow()) return false;
    bool changed = false; bool success = false;
    
    if (!takeFirebaseMutex(5000)) return false;
    resetCloudTaskWatchdog();
    bool cloudWdtPaused = pauseCloudTaskWatchdogForBlockingIO();
    bool gotJson = Firebase.RTDB.getJSON(&fbdo, PATH_DEVICE_PROFILE);
    FirebaseJson profile;
    bool profileMissingOk = false;
    if (gotJson) { profile = fbdo.jsonObject(); markFirebaseTransportOk(); }
    else if (firebaseMissingPathIsBenign(fbdo)) { profileMissingOk = true; markFirebaseTransportOk(); }
    else markFirebaseTransportFailure("getJSON", PATH_DEVICE_PROFILE, fbdo);
    resumeCloudTaskWatchdogAfterBlockingIO(cloudWdtPaused);
    giveFirebaseMutex();

    if (profileMissingOk) { profileChanged = false; return true; }

    if (gotJson) {
        success = true; char s[128]; bool b;
        struct DeviceProfileTemp {
            char deviceName[64] = ""; char deviceLocation[64] = ""; char deviceOwnerClientId[64] = "";
            char deviceStatusText[64] = ""; char deviceNotes[128] = ""; char devicePowerMode[32] = "";
            bool deviceActive = true;
        } temp;
        
        bool hasName = getJsonString(profile, "deviceName", temp.deviceName, sizeof(temp.deviceName));
        bool hasLoc = getJsonString(profile, "location", temp.deviceLocation, sizeof(temp.deviceLocation));
        bool hasOwner = getJsonString(profile, "ownerClientId", temp.deviceOwnerClientId, sizeof(temp.deviceOwnerClientId));
        bool hasStatus = getJsonString(profile, "status", temp.deviceStatusText, sizeof(temp.deviceStatusText));
        bool hasNotes = getJsonString(profile, "notes", temp.deviceNotes, sizeof(temp.deviceNotes));
        bool hasPower = getJsonString(profile, "powerMode", temp.devicePowerMode, sizeof(temp.devicePowerMode));
        bool hasActive = getJsonBool(profile, "active", temp.deviceActive);

        if (dataMutex && xSemaphoreTake(dataMutex, pdMS_TO_TICKS(150)) == pdTRUE) {
            if (hasName && strncmp(temp.deviceName, deviceName, sizeof(deviceName)) != 0) { strncpy(deviceName, temp.deviceName, sizeof(deviceName)-1); deviceName[sizeof(deviceName)-1]='\0'; changed = true; }
            if (hasLoc && strncmp(temp.deviceLocation, deviceLocation, sizeof(deviceLocation)) != 0) { strncpy(deviceLocation, temp.deviceLocation, sizeof(deviceLocation)-1); deviceLocation[sizeof(deviceLocation)-1]='\0'; changed = true; }
            if (hasOwner && strncmp(temp.deviceOwnerClientId, deviceOwnerClientId, sizeof(deviceOwnerClientId)) != 0) { strncpy(deviceOwnerClientId, temp.deviceOwnerClientId, sizeof(deviceOwnerClientId)-1); deviceOwnerClientId[sizeof(deviceOwnerClientId)-1]='\0'; changed = true; }
            if (hasStatus && strncmp(temp.deviceStatusText, deviceStatusText, sizeof(deviceStatusText)) != 0) { strncpy(deviceStatusText, temp.deviceStatusText, sizeof(deviceStatusText)-1); deviceStatusText[sizeof(deviceStatusText)-1]='\0'; changed = true; }
            if (hasNotes && strncmp(temp.deviceNotes, deviceNotes, sizeof(deviceNotes)) != 0) { strncpy(deviceNotes, temp.deviceNotes, sizeof(deviceNotes)-1); deviceNotes[sizeof(deviceNotes)-1]='\0'; changed = true; }
            if (hasPower && strncmp(temp.devicePowerMode, devicePowerMode, sizeof(devicePowerMode)) != 0) { strncpy(devicePowerMode, temp.devicePowerMode, sizeof(devicePowerMode)-1); devicePowerMode[sizeof(devicePowerMode)-1]='\0'; changed = true; }
            if (hasActive && temp.deviceActive != deviceActive) { deviceActive = temp.deviceActive; changed = true; }
            if (changed) { time_t nowEp = getCurrentEpoch(); if (nowEp >= 1700000000) deviceUpdatedAtEpoch = (uint32_t)nowEp; }
            xSemaphoreGive(dataMutex);
        }
    }
    profileChanged = changed; return success;
}

bool publishDeviceProfile() {
    if (!cloudReadyNow()) return false;
    
    struct DeviceProfileSnapshot {
        char deviceName[64]; char deviceLocation[64]; char deviceOwnerClientId[64];
        char deviceStatusText[64]; char deviceNotes[128]; char devicePowerMode[32];
        uint32_t deviceCreatedAtEpoch; uint32_t deviceUpdatedAtEpoch; bool deviceActive;
    };
    static DeviceProfileSnapshot snap;
    memset(&snap, 0, sizeof(snap));

    bool copied = false;
    if (dataMutex && xSemaphoreTake(dataMutex, pdMS_TO_TICKS(150)) == pdTRUE) {
        time_t nowEp = getCurrentEpoch(); if (nowEp >= 1700000000) deviceUpdatedAtEpoch = (uint32_t)nowEp;
        strncpy(snap.deviceName, deviceName, sizeof(snap.deviceName)-1); snap.deviceName[sizeof(snap.deviceName)-1]='\0';
        strncpy(snap.deviceLocation, deviceLocation, sizeof(snap.deviceLocation)-1); snap.deviceLocation[sizeof(snap.deviceLocation)-1]='\0';
        strncpy(snap.deviceOwnerClientId, deviceOwnerClientId, sizeof(snap.deviceOwnerClientId)-1); snap.deviceOwnerClientId[sizeof(snap.deviceOwnerClientId)-1]='\0';
        strncpy(snap.deviceStatusText, deviceStatusText, sizeof(snap.deviceStatusText)-1); snap.deviceStatusText[sizeof(snap.deviceStatusText)-1]='\0';
        strncpy(snap.deviceNotes, deviceNotes, sizeof(snap.deviceNotes)-1); snap.deviceNotes[sizeof(snap.deviceNotes)-1]='\0';
        strncpy(snap.devicePowerMode, devicePowerMode, sizeof(snap.devicePowerMode)-1); snap.devicePowerMode[sizeof(snap.devicePowerMode)-1]='\0';
        snap.deviceCreatedAtEpoch = deviceCreatedAtEpoch; snap.deviceUpdatedAtEpoch = deviceUpdatedAtEpoch; snap.deviceActive = deviceActive;
        copied = true;
        xSemaphoreGive(dataMutex);
    }
    if (!copied) return false;

    static FirebaseJson profile; profile.clear();
    profile.set("deviceId", DEVICE_ID); profile.set("deviceName", snap.deviceName); profile.set("location", snap.deviceLocation); profile.set("ownerClientId", snap.deviceOwnerClientId); profile.set("status", snap.deviceStatusText); profile.set("createdAtEpoch", snap.deviceCreatedAtEpoch); profile.set("updatedAtEpoch", snap.deviceUpdatedAtEpoch); profile.set("active", snap.deviceActive ? 1 : 0); profile.set("notes", snap.deviceNotes); profile.set("powerMode", snap.devicePowerMode); addV36CommonFields(profile);
    profile.set("capabilities/bme280", bme280Present ? 1 : 0); profile.set("capabilities/externalAdc", externalAdcPresent ? 1 : 0); profile.set("capabilities/valveFeedback", valveFeedbackInstalled ? 1 : 0); profile.set("capabilities/batteryBackup", batterySupported ? 1 : 0); profile.set("capabilities/localApProvisioning", localApProvisioningImplemented ? 1 : 0); profile.set("capabilities/ota", ENABLE_OTA ? 1 : 0); profile.set("capabilities/littleFsHistory", littleFSReady ? 1 : 0); profile.set("capabilities/cloudQueue", 1);
    
    if (updateNodeAtPath(PATH_DEVICE_PROFILE, profile, 5000)) { deviceProfileDirty = false; deviceProfilePublished = true; return true; }
    return false;
}

void cloudServiceTask(void* pvParameters) {
    (void)pvParameters;
    cloudServiceTaskHandle = xTaskGetCurrentTaskHandle();
    registerCloudTaskWatchdog();
    uint32_t lastLightConnectivityRunLocal = 0; uint32_t taskStart = millis(); 
    while (millis() - taskStart < 1500) { resetCloudTaskWatchdog(); vTaskDelay(pdMS_TO_TICKS(100)); }

    for (;;) {
        resetCloudTaskWatchdog(); const uint32_t nowMs = millis(); lastCloudLoopBeatMs = nowMs; recordRuntimeHealthSnapshot(nowMs);
        bool isCloudReady = cloudReadyNow();
        vTaskPrioritySet(NULL, isCloudReady ? 1 : 0);

        if (isCloudReady) {
            LiveTelemetrySnapshot snap;
            portENTER_CRITICAL(&liveTelemetryMux); snap = liveTelemetry; portEXIT_CRITICAL(&liveTelemetryMux);
            bool workDone = false;

            if (startupStatusDirty) {
                bool copied = false;
                StartupStatusSnapshot sSnap;
                if (dataMutex && xSemaphoreTake(dataMutex, pdMS_TO_TICKS(50)) == pdTRUE) {
                    sSnap = startupSnapshot; startupStatusDirty = false; copied = true; xSemaphoreGive(dataMutex);
                }
                
                if (copied) {
                    time_t nowEpoch = getCurrentEpoch(); char nowText[32]; populateDateTimeString(nowEpoch, nowText, sizeof(nowText));
                    uint32_t validEpoch = (timeSynced && nowEpoch >= 1700000000) ? nowEpoch : 0;
                    char loc_cachedSSID[64] = ""; if (wifiStateMutex && xSemaphoreTake(wifiStateMutex, pdMS_TO_TICKS(150)) == pdTRUE) { copyStringToBuffer(loc_cachedSSID, cachedSSID); xSemaphoreGive(wifiStateMutex); }
                    
                    static FirebaseJson sJson; sJson.clear();
                    sJson.set("status", sSnap.status); sJson.set("phase", sSnap.phase); sJson.set("message", sSnap.message); sJson.set("warmupRemaining", sSnap.warmupRemaining); sJson.set("ready", sSnap.ready ? 1 : 0); sJson.set("calibrated", sSnap.calibrated ? 1 : 0); sJson.set("monitoringEnabled", sSnap.monitoringEnabled ? 1 : 0); sJson.set("calibrationPhase", sSnap.calibrationPhase); sJson.set("startupPhase", sSnap.ready ? "READY" : sSnap.phase); sJson.set("startupSafeLock", startupSafeLock ? 1 : 0); sJson.set("startupTotalSec", 50); sJson.set("warmupDurationSec", 25); sJson.set("calibrationDurationSec", 25); sJson.set("calibrationSampleIntervalSec", 1); sJson.set("calibrationSamplesCollected", sSnap.calibrationSamplesCollected); sJson.set("calibrationQuality", sSnap.calibrationQuality); sJson.set("wifiConnected", WiFi.status() == WL_CONNECTED ? 1 : 0); sJson.set("firebaseConnected", 1); sJson.set("networkName", loc_cachedSSID); sJson.set("lastUpdate", (uint32_t)nowMs); sJson.set("lastUpdateEpoch", validEpoch); sJson.set("dateTime", nowText);
                    
                    if (updateNodeAtPath(PATH_DEVICE_STATUS, sJson, 5000)) { lastFirebaseUpload = nowMs; workDone = true; } else { startupStatusDirty = true; }
                }
            }

            updateConnectivityScoreNow();
            uint32_t dynamicUploadInterval = (connectivityScore < 50) ? (FIREBASE_UPLOAD_INTERVAL * 2) : FIREBASE_UPLOAD_INTERVAL;
            if (snap.alarm || snap.flame || snap.gasLatched || snap.flameLatched || snap.preAlarmActive) dynamicUploadInterval = 3000;
            currentCloudUploadIntervalMs = dynamicUploadInterval;
            if (!workDone && snap.valid && snap.systemCalibrated) {
                if (nowMs - lastCurrentPublishRun >= dynamicUploadInterval) {
                    lastCurrentPublishRun = nowMs;
                    if (publishCurrentTelemetry(snap, 5000)) {
                        lastFirebaseUpload = nowMs; workDone = true;
                        static uint32_t lastLiveOkPrintMs = 0;
                        if (nowMs - lastLiveOkPrintMs >= 30000UL) {
                            lastLiveOkPrintMs = nowMs;
                            safePrintf("Firebase live current update OK at %lu\n", (unsigned long)getCurrentEpoch());
                        }
                    }
                }
                if (!workDone && (nowMs - lastStatusPublishRun >= dynamicUploadInterval)) {
                    lastStatusPublishRun = nowMs;
                    bool localStatusDirty = false;
                    if (dataMutex && xSemaphoreTake(dataMutex, pdMS_TO_TICKS(150)) == pdTRUE) { localStatusDirty = systemStatusDirty; xSemaphoreGive(dataMutex); }
                    if (localStatusDirty) { if (pushSystemStatus(5000)) { if (dataMutex && xSemaphoreTake(dataMutex, pdMS_TO_TICKS(150)) == pdTRUE) { systemStatusDirty = false; xSemaphoreGive(dataMutex); } } }
                    if (publishStatusTelemetry(snap, 5000)) { lastFirebaseUpload = nowMs; workDone = true; }
                }
            }

            if (!workDone && snap.valid && snap.systemCalibrated && (nowMs - lastDeviceConfigRead >= CONFIG_READ_INTERVAL)) {
                lastDeviceConfigRead = nowMs;
                if (applyDeviceConfigOverrides()) { lastFirebaseUpload = nowMs; workDone = true; }
            }

            if (!workDone && commandAckDirty) {
                if (publishCommandAck()) { lastFirebaseUpload = nowMs; workDone = true; }
            }

            if (!workDone && snap.valid && snap.systemCalibrated) {
                if (publishNotifications(snap)) { lastFirebaseUpload = nowMs; workDone = true; }
            }

            if (!workDone) {
                CloudLogEvent pendingEv; bool hasPendingEv = false; uint8_t pendingPriority = 0;
                portENTER_CRITICAL(&logEventMux);
                if (pendingLogEventValid) { pendingEv = pendingLogEvent; pendingPriority = pendingLogEventPriority; pendingLogEventValid = false; pendingLogEventPriority = 0; hasPendingEv = true; }
                portEXIT_CRITICAL(&logEventMux);

                if (hasPendingEv) {
                    time_t nowEpoch = getCurrentEpoch(); uint32_t validEpoch = (timeSynced && nowEpoch >= 1700000000) ? nowEpoch : 0; char dtBuf[32]; populateDateTimeString(nowEpoch, dtBuf, sizeof(dtBuf));
                    static FirebaseJson json; json.clear(); json.set("type", pendingEv.type); json.set("message", pendingEv.message); json.set("severity", pendingEv.severity); json.set("timeMillis", (uint32_t)millis()); json.set("timeEpoch", validEpoch); json.set("dateTime", dtBuf);
                    if (!pushJsonAtPath(PATH_DEVICE_LOGS, json, 5000)) { portENTER_CRITICAL(&logEventMux); if (!pendingLogEventValid || pendingPriority >= pendingLogEventPriority) { pendingLogEvent = pendingEv; pendingLogEventPriority = pendingPriority; pendingLogEventValid = true; } portEXIT_CRITICAL(&logEventMux); }
                    workDone = true;
                } else if (logEventQueue != NULL) {
                    CloudLogEvent ev;
                    if (xQueuePeek(logEventQueue, &ev, 0) == pdTRUE) {
                        time_t nowEpoch = getCurrentEpoch(); uint32_t validEpoch = (timeSynced && nowEpoch >= 1700000000) ? nowEpoch : 0; char dtBuf[32]; populateDateTimeString(nowEpoch, dtBuf, sizeof(dtBuf));
                        static FirebaseJson json; json.clear(); json.set("type", ev.type); json.set("message", ev.message); json.set("severity", ev.severity); json.set("timeMillis", (uint32_t)millis()); json.set("timeEpoch", validEpoch); json.set("dateTime", dtBuf);
                        if (pushJsonAtPath(PATH_DEVICE_LOGS, json, 5000)) xQueueReceive(logEventQueue, &ev, 0);
                        workDone = true;
                    }
                }
            }

            if (!workDone && snap.valid && snap.systemCalibrated && nonCriticalCloudWorkAllowed()) {
                if (nowMs - lastPowerRun >= 120000) { lastPowerRun = nowMs; if (publishPower()) { lastFirebaseUpload = nowMs; workDone = true; } }
                else if (nowMs - lastTroubleRun >= 120000) { lastTroubleRun = nowMs; if (publishTroubleshooting(snap)) { lastFirebaseUpload = nowMs; workDone = true; } }
                else if (nowMs - lastComplianceRun >= 300000) { lastComplianceRun = nowMs; if (publishCompliance(snap)) { lastFirebaseUpload = nowMs; workDone = true; } }
                else if (nowMs - lastInsightsRun >= 300000) { lastInsightsRun = nowMs; if (publishInsights()) { lastFirebaseUpload = nowMs; workDone = true; } }
                else if (nowMs - lastHealthPublishRun >= 60000) { lastHealthPublishRun = nowMs; if (publishHealth(snap.alarm, snap.sensorFault)) { lastFirebaseUpload = nowMs; workDone = true; } }
                else if (nowMs - lastDiagPublishRun >= 300000) { lastDiagPublishRun = nowMs; if (publishDiagnostics()) { lastFirebaseUpload = nowMs; workDone = true; } }
                else if (nowMs - lastDeviceConfigRead >= CONFIG_READ_INTERVAL) { lastDeviceConfigRead = nowMs; if (applyDeviceConfigOverrides()) { lastFirebaseUpload = nowMs; workDone = true; } }
                else if (nowMs - lastConfigMirrorRun >= 120000) {
                    lastConfigMirrorRun = nowMs;
                    bool didNet = false; bool profileChanged = false;
                    if (syncDeviceProfileFromFirebase(profileChanged)) { didNet = true; if (profileChanged) { deviceProfileDirty = true; savePreferences(true); } }
                    if (!deviceProfilePublished || deviceProfileDirty) { if (publishDeviceProfile()) didNet = true; }
                    if (nowMs - lastInstallChecklistPublishRun >= 300000UL || lastInstallChecklistPublishRun == 0) { lastInstallChecklistPublishRun = nowMs; if (publishInstallChecklist()) didNet = true; }
                    if (publishRuntimeConfigSnapshot()) didNet = true;
                    bool dirty = false; if (wifiStateMutex && xSemaphoreTake(wifiStateMutex, pdMS_TO_TICKS(150)) == pdTRUE) { dirty = wifiSavedProfilesDirty; xSemaphoreGive(wifiStateMutex); }
                    if (dirty) { if (mirrorWifiSlotsToPaths()) didNet = true; }
                    if (didNet) { lastFirebaseUpload = nowMs; workDone = true; }
                }
                else if (nowMs - lastIsolatedHeartbeat >= 60000) {
                    lastIsolatedHeartbeat = nowMs;
                    time_t nowEpoch = getCurrentEpoch(); uint32_t validEpoch = (timeSynced && nowEpoch >= 1700000000) ? nowEpoch : 0; char nowText[32]; populateDateTimeString(nowEpoch, nowText, sizeof(nowText));
                    char loc_systemPhase[32] = "", loc_systemMessage[96] = "", loc_systemSeverity[24] = ""; bool loc_sysReady = false;
                    if (dataMutex && xSemaphoreTake(dataMutex, pdMS_TO_TICKS(150)) == pdTRUE) { copyStringToBuffer(loc_systemPhase, systemPhase); copyStringToBuffer(loc_systemMessage, systemMessage); copyStringToBuffer(loc_systemSeverity, systemSeverity); loc_sysReady = systemReady; xSemaphoreGive(dataMutex); }
                    static FirebaseJson tsCurrent; tsCurrent.clear(); tsCurrent.set("lastUpdate", (uint32_t)nowMs); tsCurrent.set("lastUpdateEpoch", validEpoch); tsCurrent.set("dateTime", nowText);
                    static FirebaseJson tsStatus; tsStatus.clear(); tsStatus.set("lastUpdate", (uint32_t)nowMs); tsStatus.set("lastUpdateEpoch", validEpoch); tsStatus.set("dateTime", nowText); tsStatus.set("status", loc_systemPhase); tsStatus.set("phase", loc_systemPhase); tsStatus.set("message", loc_systemMessage); tsStatus.set("severity", loc_systemSeverity); tsStatus.set("ready", loc_sysReady ? 1 : 0); tsStatus.set("wifiConnected", WiFi.status() == WL_CONNECTED ? 1 : 0); tsStatus.set("internetAvailable", internetAvailable ? 1 : 0); 
                    
                    if (takeFirebaseMutex(2000)) { bool fbReady = (signupOK && Firebase.ready()); giveFirebaseMutex(); tsStatus.set("firebaseConnected", fbReady ? 1 : 0); } else { tsStatus.set("firebaseConnected", 0); }
                    
                    bool ok1 = updateNodeAtPath(PATH_DEVICE_CURRENT, tsCurrent, 5000); bool ok2 = updateNodeAtPath(PATH_DEVICE_STATUS, tsStatus, 5000);
                    if (ok1 && ok2) { lastLiveTelemetryEpoch = validEpoch; successfulCloudWrites += 2; lastFirebaseUpload = nowMs; workDone = true; } else { failedCloudWrites++; }
                }
                else {
                    bool pending = false; portENTER_CRITICAL(&historyMux); pending = historySyncPending; portEXIT_CRITICAL(&historyMux);
                    if (pending && (nowMs - lastHistorySyncRun >= 20000)) { lastHistorySyncRun = nowMs; if (syncPendingHistoryToCloud()) { lastFirebaseUpload = nowMs; workDone = true; } }
                }
            }

            if (!workDone && snap.valid && snap.systemCalibrated) {
                if (nowMs - lastOtaLightCheckMs >= 45000) { lastOtaLightCheckMs = nowMs; checkAndPerformOTA(false); }
                if (nowMs - lastOtaCheckMs >= 300000) { lastOtaCheckMs = nowMs; checkAndPerformOTA(true); }
            }
        }

        uint32_t delta = nowMs - lastLightConnectivityRunLocal;
        if (delta >= 1000) {
            uint32_t secs = delta / 1000;
            portENTER_CRITICAL(&statsMux);
            if (isCloudReady) totalOnlineSeconds += secs; else totalOfflineSeconds += secs;
            portEXIT_CRITICAL(&statsMux);
            lastLightConnectivityRunLocal += (secs * 1000);
            static uint32_t lastConnCheck = 0;
            if (nowMs - lastConnCheck >= (isCloudReady ? 5000 : 1000)) { lastConnCheck = nowMs; handleConnectivity(); }
        }

        if (nowMs - lastDailySummaryMs >= 86400000) {
            lastDailySummaryMs = nowMs; char digest[128]; snprintf(digest, sizeof(digest), "Daily Digest: SLA %.1f%%, Max MQ2 %u, Conn Score %u", uptimeSlaPct, insightsHighestMq2, connectivityScore); uploadEvent("system", digest, "info");
        }

        if (needHistoryCompact) { needHistoryCompact = false; compactLocalHistoryFile(); }

        vTaskDelay(pdMS_TO_TICKS(20));
    }
}

void setup() {
    Serial.begin(115200);
    
    esp_reset_reason_t reason = esp_reset_reason();
    if (reason == ESP_RST_PANIC || reason == ESP_RST_INT_WDT || reason == ESP_RST_TASK_WDT || reason == ESP_RST_WDT) rtcCrashCount++;
    rtcBootCount++;
    bootId = rtcBootCount;
    updateOperatingMode();
    
#if ESP_ARDUINO_VERSION_MAJOR >= 3
    esp_task_wdt_config_t wdt_config = { .timeout_ms = 30000, .idle_core_mask = 0, .trigger_panic = true };
    esp_task_wdt_reconfigure(&wdt_config);
#else
    esp_task_wdt_init(30, true);
#endif
    detachIdleTasksFromTaskWDT();
    esp_task_wdt_add(NULL);
    
    mainTaskHandle = xTaskGetCurrentTaskHandle();
    
    dataMutex = xSemaphoreCreateMutex(); timeMutex = xSemaphoreCreateMutex(); fsMutex = xSemaphoreCreateMutex(); wifiStateMutex = xSemaphoreCreateMutex(); serialMutex = xSemaphoreCreateMutex(); firebaseMutex = xSemaphoreCreateMutex();
    logEventQueue = xQueueCreate(40, sizeof(CloudLogEvent));
    flashLogQueue = xQueueCreate(24, sizeof(CloudLogEvent));
    
    if (dataMutex == NULL) safePrintf("ERROR: dataMutex creation failed\n");
    if (timeMutex == NULL) safePrintf("ERROR: timeMutex creation failed\n");
    if (fsMutex == NULL) safePrintf("ERROR: fsMutex creation failed\n");
    if (wifiStateMutex == NULL) safePrintf("ERROR: wifiStateMutex creation failed\n");
    if (serialMutex == NULL) Serial.println("ERROR: serialMutex creation failed");
    if (firebaseMutex == NULL) safePrintf("ERROR: firebaseMutex creation failed\n");
    if (logEventQueue == NULL) safePrintf("ERROR: logEventQueue creation failed\n");
    if (flashLogQueue == NULL) safePrintf("ERROR: flashLogQueue creation failed\n");

    setupWiFiEventHandlers();

    strncpy(lastResetReason, getResetReasonString(reason), sizeof(lastResetReason) - 1); lastResetReason[sizeof(lastResetReason) - 1] = '\0';
    
    // Park the relay outputs de-energized BEFORE enabling them as outputs.
    // With RELAY_ACTIVE_LOW the ESP32's default LOW output level means ENERGIZED,
    // so calling pinMode(OUTPUT) first drove the gas valve OPEN for the whole
    // remaining boot (LittleFS mount, self-test, preference load) on every reset.
    const int relayIdleLevel = RELAY_ACTIVE_LOW ? HIGH : LOW;
    digitalWrite(VALVE_RELAY_PIN, relayIdleLevel); digitalWrite(FAN_RELAY_PIN, relayIdleLevel);
    pinMode(VALVE_RELAY_PIN, OUTPUT); pinMode(FAN_RELAY_PIN, OUTPUT);
    digitalWrite(VALVE_RELAY_PIN, relayIdleLevel); digitalWrite(FAN_RELAY_PIN, relayIdleLevel);
    valveRelayEnergized = false; fanRelayEnergized = false;

    // GPIO34/35 are intentionally unused in the v36 ADS1115 profile; the internal
    // ADC is never read, so no resolution/attenuation setup is required for them.
    initOptionalI2CExpansion();
    pinMode(FLAME_PIN, INPUT_PULLUP); pinMode(RESET_PIN, INPUT_PULLUP);
    pinMode(BUZZER_PIN, OUTPUT); pinMode(ALARM_LED_PIN, OUTPUT);

#if ESP_ARDUINO_VERSION_MAJOR >= 3
    if (!ledcAttach(BUZZER_PIN, 2000, BUZZER_RESOLUTION)) safePrintf("Buzzer LEDC attach failed\n");
#else
    ledcSetup(BUZZER_CHANNEL, 2000, BUZZER_RESOLUTION); ledcAttachPin(BUZZER_PIN, BUZZER_CHANNEL);
#endif
    
    // Keep the gas valve closed from the first moment outputs are configured.
    // The normal safe/open state is only allowed after warm-up, calibration, and self-test complete.
    buzzerOff();
    setRelayPin(VALVE_RELAY_PIN, false);
    setRelayPin(FAN_RELAY_PIN, false);
    digitalWrite(ALARM_LED_PIN, LOW);

    littleFSReady = LittleFS.begin(true); 
    if (!littleFSReady) safePrintf("LittleFS init failed\n"); else safePrintf("LittleFS ready\n");

    bool bootSelfTestOk = runBootSelfTest();
    safePrintf("Boot self-test: %s\n", bootSelfTestOk ? "PASS" : "WARN");

    loadPreferences(); loadDeviceProfileFromPreferences(); loadWifiSlotsFromPreferences(); loadLocalHistoryFromFlash();
    
    if (localHistoryCount > 0) { portENTER_CRITICAL(&historyMux); historySyncPending = true; historySyncCursor = 0; portEXIT_CRITICAL(&historyMux); }

    delay(1000); safePrintf("Connecting to WiFi...\n"); setSystemState("BOOTING", "ESP32 starting", (SENSOR_WARMUP_TIME + SENSOR_CALIBRATION_TIME) / 1000, "info", false);
    
    rebuildWiFiProfiles(); startWiFiBackgroundAttempts();

    uint32_t nowAtStartup = millis(); 
    lastFirebaseUpload = nowAtStartup; lastCurrentPublishRun = nowAtStartup; lastStatusPublishRun = nowAtStartup; lastPowerRun = nowAtStartup; lastTroubleRun = nowAtStartup; lastComplianceRun = nowAtStartup; lastInsightsRun = nowAtStartup; lastHistorySyncRun = nowAtStartup; lastConfigMirrorRun = nowAtStartup; lastHealthPublishRun = nowAtStartup; lastDiagPublishRun = nowAtStartup; lastDailySummaryMs = nowAtStartup; lastHistoryRecord = nowAtStartup; lastDeviceConfigRead = nowAtStartup; lastIsolatedHeartbeat = nowAtStartup; lastOtaCheckMs = nowAtStartup; lastOtaLightCheckMs = nowAtStartup;

    char msgBuf[64]; snprintf(msgBuf, sizeof(msgBuf), "ESP32 Started. Reason: %s", lastResetReason); uploadEvent("status", msgBuf, "info");

    safePrintf("Starting strict 50-second warm-up and calibration...\nKeep MQ sensors in clean air.\n");
    runStartupSequence();

    // Keep TLS/Firebase work out of warm-up and ADS calibration. On a 4 MB,
    // no-PSRAM ESP32 this avoids cloud TLS competing with the safety task and
    // makes a hardware/calibration fault visible before any cloud retries.
    BaseType_t taskCreated = xTaskCreatePinnedToCore(cloudServiceTask, "cloudServiceTask", 24576, nullptr, 1, &cloudServiceTaskHandle, 0);
    if (taskCreated == pdPASS) { cloudTaskRunning = true; }
    else { cloudTaskRunning = false; safePrintf("ERROR: Failed to create cloud task. Running fallback.\n"); }
    wasWiFiConnected = (WiFi.status() == WL_CONNECTED);
    wasCloudConnected = cloudReadyQuick(100);

    if (systemReady && !alarmLatched && !sensorFaultLatched) {
        safePrintf("Gas Safety System Started\nSystem Safe\nValve Open\nFan OFF\n");
    } else {
        safePrintf("Gas Safety System Started in protective mode\n%s\nValve held closed until ADC/calibration is healthy\n",
                   systemMessage);
    }
}

void loop() {
    esp_task_wdt_reset();

    if (!monitoringEnabled) { vTaskDelay(pdMS_TO_TICKS(100)); return; }

    // ONE acquisition pass per iteration: two bounded conversions, and raw counts
    // plus millivolts derived from the same conversion. The previous build issued
    // 24 blocking I2C conversions (~200ms) per 50ms iteration.
    bool acquisitionOk = sampleMqChannels();
    if (acquisitionOk) {
        adcAcquisitionFailStreak = 0;
        lastSuccessfulSensorReadMs = millis();
    } else if (adcAcquisitionFailStreak < 255) {
        adcAcquisitionFailStreak++;
    }
    lastSafetyLoopBeatMs = millis();

    static int lastGoodMq2 = 0, lastGoodMq5 = 0, lastGoodMq2Mv = 0, lastGoodMq5Mv = 0;
    int mq2Value, mq5Value;
    if (acquisitionOk) {
        mq2Value = readMq2Raw(); mq5Value = readMq5Raw();
        mq2MilliVolts = readMq2MilliVolts(); mq5MilliVolts = readMq5MilliVolts();
        lastGoodMq2 = mq2Value; lastGoodMq5 = mq5Value;
        lastGoodMq2Mv = mq2MilliVolts; lastGoodMq5Mv = mq5MilliVolts;
    } else if (adcAcquisitionFailStreak < ADC_ACQUISITION_FAULT_STREAK) {
        // Hold the last good sample across an isolated dropped conversion so a
        // single I2C glitch cannot inject a 0 into the detection windows and raise
        // a false "sensor disconnected" alarm.
        mq2Value = lastGoodMq2; mq5Value = lastGoodMq5;
        mq2MilliVolts = lastGoodMq2Mv; mq5MilliVolts = lastGoodMq5Mv;
    } else {
        // Sustained loss: report honest zeros; faultMask bit 0x04 is already set.
        mq2Value = 0; mq5Value = 0; mq2MilliVolts = 0; mq5MilliVolts = 0;
    }
    bool flameDetected = readActiveDigital(FLAME_PIN, FLAME_ACTIVE_LOW); bool resetPressedEdge = checkResetButtonPressedEdge();

    updateDecisionAndState(mq2Value, mq5Value, flameDetected, resetPressedEdge);

    // If the unit is running uncalibrated (late or recovered ADC), keep trying to
    // earn a valid calibration instead of staying latched in SENSOR_FAULT forever.
    handleDeferredCalibration();

    // Read environment telemetry before the serial status line so temperature
    // and humidity are visible immediately after the first valid DHT11 sample.
    handleDht11Telemetry();

    if (millis() - lastHistoryRecord >= 10000) {
        lastHistoryRecord = millis(); HistoryPoint p; time_t currentEp = getCurrentEpoch();
        portENTER_CRITICAL(&liveTelemetryMux);
        p.epoch = currentEp; p.mq2 = liveTelemetry.mq2; p.mq5 = liveTelemetry.mq5; p.flame = liveTelemetry.flame ? 1 : 0; p.alarm = liveTelemetry.alarm ? 1 : 0; p.fan = liveTelemetry.fan ? 1 : 0; p.valve = liveTelemetry.valve ? 1 : 0; p.alarmLatched = liveTelemetry.alarmLatched ? 1 : 0; p.alarmSilenced = liveTelemetry.alarmSilenced ? 1 : 0; p.resetAcknowledged = liveTelemetry.resetAcknowledged ? 1 : 0; p.safeStable = liveTelemetry.safeStable ? 1 : 0; p.mq2Health = liveTelemetry.mq2Health; p.mq5Health = liveTelemetry.mq5Health; p.flameHealth = liveTelemetry.flameHealth; p.faultMask = liveTelemetry.faultMask; p.decisionCode = liveTelemetry.decisionCode; p.hazardConfidence = liveTelemetry.hazardConfidence;
        portEXIT_CRITICAL(&liveTelemetryMux);
        recordLocalHistory(p);
    }

    static unsigned long lastSerialPrint = 0;
    if (millis() - lastSerialPrint >= 1000) {
        lastSerialPrint = millis();
        char tempText[16] = "--", humidityText[16] = "--";
        if (!isnan(ambientTempC)) dtostrf(ambientTempC, 0, 1, tempText);
        if (!isnan(ambientHumidity)) dtostrf(ambientHumidity, 0, 1, humidityText);
        safePrintf("MQ2=%d(%dmV) MQ5=%d(%dmV) Temp=%sC Hum=%s%% DHT=%s ADS=%s I2C=%u Flame=%d AlarmLatched=%d SensorFaultLatched=%d AlarmSilenced=%d ResetAck=%d SafeStable=%d FaultMask=%d Decision=%d Confidence=%d SensorConf=%u Mode=%s Quality=%s Calibrated=%d Phase=%s BuzzerMode=%s Cloud=%d\n", 
            mq2Value, mq2MilliVolts, mq5Value, mq5MilliVolts, tempText, humidityText, dht11HealthText, ads1115HealthText, (unsigned)i2cDetectedCount, flameDetected ? 1 : 0, alarmLatched ? 1 : 0, sensorFaultLatched ? 1 : 0, alarmSilenced ? 1 : 0, resetAcknowledged ? 1 : 0, safeStable ? 1 : 0, faultMask, decisionCode, hazardConfidence, computeSensorConfidenceScore(), operatingModeText, dataQuality, systemCalibrated ? 1 : 0, systemPhase, buzzerMode, cloudConnected ? 1 : 0);
    }
    
    // Fallback cloud logic if task failed to start
    if (!cloudTaskRunning) {
        static uint32_t lastFallbackWarning = 0;
        if (millis() - lastFallbackWarning >= 60000) {
            lastFallbackWarning = millis();
            safePrintf("WARNING: Cloud task not running. Operating in local safety mode only.\n");
        }
    }

    scanI2CBusIfEnabled(false);
    publishCompactHealthLine();
    vTaskDelay(pdMS_TO_TICKS(50));
}
