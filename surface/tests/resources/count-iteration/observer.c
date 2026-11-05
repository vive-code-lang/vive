/*
 * Finite real-file observer for the separately frozen count/resource cohorts.
 * This is authored test machinery, not a model of the Source language.
 * Select exactly one callable ABI; never cast an incompatible function pointer.
 */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

#if (defined(VIVE_OBSERVER_REPORT) + defined(VIVE_OBSERVER_PREHEADER) + \
     defined(VIVE_OBSERVER_M1)) != 1
#error "Select exactly one VIVE_OBSERVER_REPORT, VIVE_OBSERVER_PREHEADER or VIVE_OBSERVER_M1"
#endif

#if defined(VIVE_OBSERVER_REPORT)
enum { INPUT_COUNT = 3, OUTPUT_COUNT = 3 };
extern bool vive_loop(uint64_t, uint64_t, uint64_t,
                      uint64_t *, uint64_t *, uint64_t *);
#elif defined(VIVE_OBSERVER_PREHEADER)
enum { INPUT_COUNT = 3, OUTPUT_COUNT = 1 };
extern bool vive_loop(uint64_t, uint64_t, uint64_t, uint64_t *);
#else
enum { INPUT_COUNT = 1, OUTPUT_COUNT = 1 };
extern bool vive_loop(uint64_t, uint64_t *);
#endif

enum { CONTROL_COUNT = 10, FILE_BYTES = 3, EVENT_LIMIT = 8, READ_LIMIT = 6 };
enum {
    OPEN_REFUSED, OPEN_CODE, READ_ERROR_AT, READ_CODE,
    CLOSE_REFUSED, CLOSE_CODE, BYTE_COUNT, BYTE_0, BYTE_1, BYTE_2
};

struct observed_event {
    const char *name;
    bool has_payload;
    uint64_t payload;
};

static uint64_t controls[CONTROL_COUNT];
static FILE *reader;
/* Only compare these pointers while the opened FILE is still alive. */
static FILE *opened_file;
static uint64_t acquired_token;
static size_t open_attempts, acquisitions, read_attempts, close_attempts;
static size_t finalizations, identity_checks;
static struct observed_event events[EVENT_LIMIT];
static size_t event_count;
static unsigned live_at_each_read[READ_LIMIT];
/* -1 denotes an event that has not happened, rather than an invented 0. */
static int live_before_open = -1, live_after_open = -1;
static int live_before_close = -1, live_after_close = -1;

static void violation(const char *message) {
    fprintf(stderr, "count-resource observer contract violation: %s\n", message);
    abort();
}

static unsigned physical_live(void) {
    return reader != NULL;
}

static void event(const char *name, bool has_payload, uint64_t payload) {
    if (event_count == EVENT_LIMIT)
        violation("event capacity exceeded");
    events[event_count++] = (struct observed_event){name, has_payload, payload};
}

static void require_exact_file(uint64_t token) {
    if (!reader || !opened_file || reader != opened_file ||
        acquisitions != 1 || finalizations != 0)
        violation("read/close does not refer to the exact live opened FILE");
    if (token != acquired_token)
        violation("read/close received a different opaque native token");
    ++identity_checks;
}

bool vloop_open(uint64_t *handle, uint64_t *data) {
    if (!handle || !data || handle == data)
        violation("invalid open output places");
    if (open_attempts != 0 || reader || opened_file)
        violation("the finite observer allows only one open attempt");
    ++open_attempts;
    live_before_open = (int)physical_live();
    if (controls[OPEN_REFUSED]) {
        *data = controls[OPEN_CODE];
        live_after_open = (int)physical_live();
        event("open:err", true, *data);
        return false;
    }

    reader = tmpfile();
    if (!reader)
        violation("tmpfile failed");
    opened_file = reader;
    for (uint64_t i = 0; i < controls[BYTE_COUNT]; ++i) {
        if (fputc((int)controls[BYTE_0 + i], reader) == EOF)
            violation("writing the real temporary file failed");
    }
    if (fseek(reader, 0, SEEK_SET) != 0)
        violation("positioning the real temporary file failed");
    acquired_token = 1;
    *handle = acquired_token;
    *data = 0;
    ++acquisitions;
    live_after_open = (int)physical_live();
    event("open:ok", false, 0);
    return true;
}

bool vloop_read(uint64_t handle, uint64_t *data) {
    if (!data)
        violation("invalid read output place");
    require_exact_file(handle);
    if (read_attempts == READ_LIMIT)
        violation("read-attempt capacity exceeded");
    live_at_each_read[read_attempts] = physical_live();
    ++read_attempts;
    if (controls[READ_ERROR_AT] && read_attempts == controls[READ_ERROR_AT]) {
        *data = controls[READ_CODE];
        event("read:err", true, *data);
        return false;
    }

    int byte = fgetc(reader);
    if (byte == EOF) {
        if (ferror(reader))
            violation("reading the real temporary file failed");
        *data = 0;
        event("read:err", true, 0);
        return false;
    }
    *data = (uint64_t)byte;
    event("read:ok", true, *data);
    return true;
}

bool vloop_close(uint64_t handle, uint64_t *data) {
    if (!data)
        violation("invalid close output place");
    require_exact_file(handle);
    if (close_attempts != 0)
        violation("the consuming close was retried");
    ++close_attempts;
    live_before_close = (int)physical_live();
    if (fclose(reader) != 0)
        violation("closing the real temporary file failed");
    /* The original FILE lifetime has ended: never compare its pointer again. */
    reader = NULL;
    opened_file = NULL;
    ++finalizations;
    live_after_close = (int)physical_live();
    *data = controls[CLOSE_REFUSED] ? controls[CLOSE_CODE] : 0;
    event(controls[CLOSE_REFUSED] ? "close:err" : "close:ok",
          controls[CLOSE_REFUSED] != 0, *data);
    return !controls[CLOSE_REFUSED];
}

/* M1's real provider has these different, equally exact foreign leaf names. */
bool vexit_open(uint64_t *handle, uint64_t *data) {
    return vloop_open(handle, data);
}
bool vexit_read(uint64_t handle, uint64_t *data) {
    return vloop_read(handle, data);
}
bool vexit_close(uint64_t handle, uint64_t *data) {
    return vloop_close(handle, data);
}

static bool decimal_word(const char *arg, uint64_t *out) {
    if (!arg || !*arg)
        return false;
    uint64_t value = 0;
    for (const unsigned char *p = (const unsigned char *)arg; *p; ++p) {
        if (*p < '0' || *p > '9')
            return false;
        unsigned digit = (unsigned)(*p - '0');
        if (value > (UINT64_MAX - digit) / 10)
            return false;
        value = value * 10 + digit;
    }
    *out = value;
    return true;
}

static bool valid_controls(void) {
    if (controls[OPEN_REFUSED] > 1 || controls[CLOSE_REFUSED] > 1 ||
        controls[BYTE_COUNT] > FILE_BYTES)
        return false;
    for (size_t i = 0; i < FILE_BYTES; ++i) {
        if (controls[BYTE_0 + i] > UINT8_MAX)
            return false;
    }
    return true;
}

static void word_array(const uint64_t *values, size_t count) {
    putchar('[');
    for (size_t i = 0; i < count; ++i)
        printf("%s%" PRIu64, i ? "," : "", values[i]);
    putchar(']');
}

static void nullable_liveness(int value) {
    if (value < 0)
        fputs("null", stdout);
    else
        printf("%d", value);
}

int main(int argc, char **argv) {
    if (argc != 1 + INPUT_COUNT + CONTROL_COUNT) {
        fprintf(stderr, "expected %d public inputs followed by 10 provider controls\n",
                INPUT_COUNT);
        return 2;
    }
    uint64_t inputs[INPUT_COUNT];
    for (size_t i = 0; i < INPUT_COUNT; ++i) {
        if (!decimal_word(argv[1 + i], &inputs[i])) {
            fprintf(stderr, "invalid uint64 decimal public input %zu\n", i);
            return 2;
        }
    }
    for (size_t i = 0; i < CONTROL_COUNT; ++i) {
        if (!decimal_word(argv[1 + INPUT_COUNT + i], &controls[i])) {
            fprintf(stderr, "invalid uint64 decimal provider control %zu\n", i);
            return 2;
        }
    }
    if (!valid_controls()) {
        fputs("invalid finite observer controls (booleans, byte count or byte range)\n",
              stderr);
        return 2;
    }

    uint64_t outputs[OUTPUT_COUNT], before[OUTPUT_COUNT];
    for (size_t i = 0; i < OUTPUT_COUNT; ++i) {
        outputs[i] = 91 + i;
        before[i] = outputs[i];
    }
#if defined(VIVE_OBSERVER_REPORT)
    bool ok = vive_loop(inputs[0], inputs[1], inputs[2],
                        &outputs[0], &outputs[1], &outputs[2]);
#elif defined(VIVE_OBSERVER_PREHEADER)
    bool ok = vive_loop(inputs[0], inputs[1], inputs[2], &outputs[0]);
#else
    bool ok = vive_loop(inputs[0], &outputs[0]);
#endif

    /* Capture all observations before any observer-side leak cleanup. */
    unsigned live_after_entry = physical_live();
    printf("{\"ok\":%s,\"words\":", ok ? "true" : "false");
    word_array(outputs, ok ? OUTPUT_COUNT : 0);
    fputs(",\"outputs_before\":", stdout);
    word_array(before, OUTPUT_COUNT);
    fputs(",\"outputs_after\":", stdout);
    word_array(outputs, OUTPUT_COUNT);
    fputs(",\"events\":[", stdout);
    for (size_t i = 0; i < event_count; ++i) {
        printf("%s\"%s", i ? "," : "", events[i].name);
        if (events[i].has_payload)
            printf(":%" PRIu64, events[i].payload);
        putchar('"');
    }
    printf("],\"acquisitions\":%zu,\"read_attempts\":%zu,"
           "\"close_attempts\":%zu,\"finalizations\":%zu,\"live\":%u,"
           "\"physical\":{\"live_before_open\":",
           acquisitions, read_attempts, close_attempts, finalizations,
           live_after_entry);
    nullable_liveness(live_before_open);
    fputs(",\"live_after_open\":", stdout);
    nullable_liveness(live_after_open);
    fputs(",\"live_at_each_read\":[", stdout);
    for (size_t i = 0; i < read_attempts; ++i)
        printf("%s%u", i ? "," : "", live_at_each_read[i]);
    fputs("],\"live_before_close\":", stdout);
    nullable_liveness(live_before_close);
    fputs(",\"live_after_close\":", stdout);
    nullable_liveness(live_after_close);
    printf(",\"read_and_close_use_exact_opened_file\":%s,"
           "\"logical_native_token\":", identity_checks ? "true" : "false");
    if (acquisitions)
        printf("%" PRIu64, acquired_token);
    else
        fputs("null", stdout);
    fputs("}}\n", stdout);
    if (fflush(stdout) == EOF || ferror(stdout))
        violation("writing the observation failed");

    /* A leaked file remains live=1 in the flushed report above. This is not a
       provider close and must not increment close_attempts/finalizations. */
    if (reader) {
        if (fclose(reader) != 0)
            violation("post-observation leak cleanup failed");
        reader = NULL;
        opened_file = NULL;
    }
    return 0;
}
