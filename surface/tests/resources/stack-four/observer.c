/* Four physical files; provider inputs only, no compiler or oracle imports. */
#include "CALLER.h"
#include "PROVIDERS.h"
#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

enum { OWNER_COUNT = 4, CONTROL_COUNT = 28, EVENT_CAPACITY = 32 };
enum { BYTES_AT = 0, OPEN_AT = 4, READ_AT = 12, CLOSE_AT = 20 };
static uint64_t controls[CONTROL_COUNT];
static FILE *files[OWNER_COUNT];
static unsigned finalized[OWNER_COUNT], event_count;
static bool attempted[OWNER_COUNT];
static char events[EVENT_CAPACITY][96];
static const char *names[OWNER_COUNT] = {"A", "B", "C", "D"};

static void violation(const char *message) {
    fprintf(stderr, "stack-four observer contract violation: %s\n", message);
    abort();
}

static void event(const char *verb, unsigned which, bool ok, uint64_t value) {
    if (which >= OWNER_COUNT || event_count >= EVENT_CAPACITY)
        violation("event capacity or identity exceeded");
    int written = snprintf(events[event_count], sizeof events[event_count],
        "%s:%s:%s:%" PRIu64, verb, names[which], ok ? "ok" : "err", value);
    if (written < 0 || (size_t)written >= sizeof events[event_count])
        violation("event text did not fit");
    ++event_count;
}

static unsigned live_identity(uint64_t handle) {
    if (handle < 1 || handle > OWNER_COUNT)
        violation("invalid opaque identity");
    unsigned which = (unsigned)handle - 1;
    if (!files[which] || finalized[which])
        violation("read or close of an unavailable owner");
    return which;
}

static bool open_file(unsigned which, uint64_t *handle, uint64_t *data) {
    if (which >= OWNER_COUNT || !handle || !data || handle == data)
        violation("invalid acquisition outputs");
    if (attempted[which] || files[which] || finalized[which])
        violation("duplicate acquisition");
    attempted[which] = true;
    unsigned control = OPEN_AT + 2 * which;
    if (controls[control]) {
        *data = controls[control + 1];
        event("open", which, false, *data);
        return false;
    }
    files[which] = tmpfile();
    if (!files[which] || fputc((int)controls[BYTES_AT + which], files[which]) == EOF)
        violation("opening or seeding the real file failed");
    if (fflush(files[which]) || fseek(files[which], 0, SEEK_SET))
        violation("rewinding the real file failed");
    *handle = which + 1;
    *data = 0;
    event("open", which, true, *handle);
    return true;
}

bool vstack408_a(uint64_t *handle, uint64_t *data) { return open_file(0, handle, data); }
bool vstack408_b(uint64_t *handle, uint64_t *data) { return open_file(1, handle, data); }
bool vstack408_c(uint64_t *handle, uint64_t *data) { return open_file(2, handle, data); }
bool vstack408_d(uint64_t *handle, uint64_t *data) { return open_file(3, handle, data); }

bool vstack408_read(uint64_t handle, uint64_t *data) {
    if (!data)
        violation("invalid read output");
    unsigned which = live_identity(handle), control = READ_AT + 2 * which;
    if (controls[control]) {
        *data = controls[control + 1];
        event("read", which, false, *data);
        return false;
    }
    int byte = fgetc(files[which]);
    if (byte == EOF)
        violation("real file read failed or exhausted its one byte");
    *data = (uint64_t)byte;
    event("read", which, true, *data);
    return true;
}

bool vstack408_finish(uint64_t handle, uint64_t *data) {
    if (!data)
        violation("invalid finalizer output");
    unsigned which = live_identity(handle), control = CLOSE_AT + 2 * which;
    if (fclose(files[which]))
        violation("real fclose failed");
    files[which] = NULL;
    ++finalized[which];
    *data = controls[control + 1];
    bool ok = controls[control] == 0;
    event("close", which, ok, *data);
    return ok;
}

static uint64_t number(const char *arg) {
    if (!*arg)
        violation("empty integer argument");
    for (const char *p = arg; *p; ++p)
        if (*p < '0' || *p > '9')
            violation("integer argument must contain only decimal digits");
    char *end;
    errno = 0;
    uintmax_t value = strtoumax(arg, &end, 10);
    if (errno || *end || value > UINT64_MAX)
        violation("integer argument exceeds an unsigned word");
    return (uint64_t)value;
}

int main(int argc, char **argv) {
    if (argc != 32)
        return 2;
    uint64_t entry = number(argv[1]), flow = number(argv[2]), value = number(argv[3]);
    if (entry != 3 && entry != 4)
        return 2;
    for (unsigned i = 0; i < CONTROL_COUNT; ++i)
        controls[i] = number(argv[i + 4]);
    for (unsigned i = 0; i < OWNER_COUNT; ++i) {
        if (controls[BYTES_AT + i] > 255)
            violation("physical byte argument exceeds 255");
        for (unsigned base = OPEN_AT; base <= CLOSE_AT; base += 8)
            if (controls[base + 2 * i] > 1)
                violation("outcome flags must be 0 or 1");
    }
    uint64_t words[2] = {UINT64_C(987654321), UINT64_C(987654322)};
    bool ok = entry == 3 ? vive_stack408_run3(flow, value, words, words + 1)
                         : vive_stack408_run4(flow, value, words, words + 1);
    int failure = 0;
    if (!ok && (words[0] != UINT64_C(987654321) || words[1] != UINT64_C(987654322)))
        failure = 3;
    for (unsigned i = 0; i < OWNER_COUNT; ++i)
        if (files[i])
            failure = failure ? failure : 4;
    printf("{\"status\":\"%s\",\"words\":[", ok ? "returned" : "trap");
    if (ok)
        printf("%" PRIu64 ",%" PRIu64, words[0], words[1]);
    printf("],\"raw_words\":[%" PRIu64 ",%" PRIu64 "],\"events\":[", words[0], words[1]);
    for (unsigned i = 0; i < event_count; ++i)
        printf("%s\"%s\"", i ? "," : "", events[i]);
    printf("],\"finalizations\":[%u,%u,%u,%u],\"live\":[%s,%s,%s,%s]}\n",
        finalized[0], finalized[1], finalized[2], finalized[3],
        files[0] ? "true" : "false", files[1] ? "true" : "false",
        files[2] ? "true" : "false", files[3] ? "true" : "false");
    /* Record leaks first; best-effort process cleanup never turns them into a pass. */
    for (unsigned i = 0; i < OWNER_COUNT; ++i)
        if (files[i] && fclose(files[i]))
            failure = failure ? failure : 5;
    if (fflush(stdout) || ferror(stdout))
        return 6;
    return failure;
}
