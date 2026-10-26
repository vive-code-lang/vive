/* Controlled host for the independent lifecycle corpus, not a production adapter. */
#include <stdbool.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <stdarg.h>
#include <string.h>

extern bool vive_pair(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
extern bool vive_retry(uint64_t, uint64_t, uint64_t *);
typedef struct { FILE *file; uint64_t remaining; } Cursor;
static Cursor cursors[3];
static char events[32][80];
static unsigned event_count, open_attempt;
static uint64_t fail_open, fail_close, try_refuse;
static const char *input_path;

static void event(const char *format, ...) {
    if (event_count == 32) exit(10);
    va_list args; va_start(args, format);
    int written = vsnprintf(events[event_count++], 80, format, args);
    va_end(args);
    if (written < 0 || written >= 80) exit(11);
}
static Cursor *live(uint64_t handle) {
    if (handle < 1 || handle > 2 || !cursors[handle].file) exit(12);
    return &cursors[handle];
}
bool vf_open(uint64_t start, uint64_t count, uint64_t *handle) {
    unsigned id = ++open_attempt;
    if (id > 2) exit(13);
    if (fail_open == id) { event("open-refused:%u", id); return false; }
    if (start > 4 || count > 4) exit(14);
    FILE *file = fopen(input_path, "rb");
    if (!file || fseek(file, (long)start, SEEK_SET)) exit(15);
    cursors[id] = (Cursor){file, count}; *handle = id;
    event("open:%u", id); return true;
}
bool vf_next(uint64_t handle, uint64_t *item) {
    Cursor *cursor = live(handle);
    if (!cursor->remaining) { event("eof:%" PRIu64, handle); return false; }
    int byte = fgetc(cursor->file);
    if (byte == EOF) {
        if (ferror(cursor->file)) exit(16);
        event("eof:%" PRIu64, handle); return false;
    }
    cursor->remaining--; *item = (uint64_t)byte;
    event("read:%" PRIu64 ":%d", handle, byte); return true;
}
bool vf_destroy(uint64_t handle) {
    Cursor *cursor = live(handle);
    int result = fclose(cursor->file); cursor->file = NULL;
    bool ok = result == 0 && fail_close != handle;
    event("close:%" PRIu64 ":%s", handle, ok ? "ok" : "err");
    return ok; /* Consumed on both outcomes. */
}
bool vf_try_destroy(uint64_t handle) {
    (void)live(handle);
    if (try_refuse || fail_close == handle) {
        event("try-refused:%" PRIu64, handle); return false;
    }
    /* This test's accepted try-close must complete; unexpected OS failure is
       a harness error, not a fabricated retained-custody language outcome. */
    if (!vf_destroy(handle)) exit(17);
    return true;
}
int main(int argc, char **argv) {
    if (argc != 10) return 2;
    input_path = argv[2];
    uint64_t a = strtoull(argv[3], NULL, 10), ac = strtoull(argv[4], NULL, 10);
    uint64_t b = strtoull(argv[5], NULL, 10), bc = strtoull(argv[6], NULL, 10);
    fail_open = strtoull(argv[7], NULL, 10);
    fail_close = strtoull(argv[8], NULL, 10);
    try_refuse = strtoull(argv[9], NULL, 10);
    uint64_t out = UINT64_C(16045690985124854494);
    bool ok;
    if (!strcmp(argv[1], "pair")) ok = vive_pair(a, ac, b, bc, &out);
    else if (!strcmp(argv[1], "retry")) ok = vive_retry(a, ac, &out);
    else return 3;
    if (!ok && out != UINT64_C(16045690985124854494)) return 4;
    unsigned remaining = (cursors[1].file != NULL) + (cursors[2].file != NULL);
    printf("{\"status\":\"%s\",\"value\":", ok ? "ok" : "err");
    if (ok) printf("%" PRIu64, out); else fputs("null", stdout);
    fputs(",\"events\":[", stdout);
    for (unsigned i = 0; i < event_count; i++) printf("%s\"%s\"", i ? "," : "", events[i]);
    printf("],\"live\":%u}\n", remaining);
    return remaining ? 5 : 0;
}
