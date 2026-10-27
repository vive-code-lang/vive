/* Two physical files; provider inputs only, no compiler/oracle imports. */
#include <stdbool.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

extern bool vive_nested(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
static uint64_t controls[12];
static FILE *files[2];
static unsigned finalized[2], event_count;
static char events[16][96];
static const char *names[] = {"outer", "inner"};

static void event(const char *verb, unsigned which, bool ok, bool payload, uint64_t value) {
    if (which > 1 || event_count == 16) abort();
    if (payload) snprintf(events[event_count++], 96, "%s:%s:%s:%" PRIu64, verb, names[which], ok ? "ok" : "err", value);
    else snprintf(events[event_count++], 96, "%s:%s:%s", verb, names[which], ok ? "ok" : "err");
}
static bool open_file(unsigned which, uint64_t *handle, uint64_t *data) {
    if (files[which]) abort();
    unsigned control = 2 * which;
    if (controls[control]) {
        *data = controls[control + 1]; event("open", which, false, true, *data); return false;
    }
    if (controls[10 + which] > 255) abort();
    files[which] = tmpfile();
    if (!files[which] || fputc((int)controls[10 + which], files[which]) == EOF) abort();
    rewind(files[which]); *handle = which + 1; *data = 0;
    event("open", which, true, false, 0); return true;
}
bool vnested_outer(uint64_t *handle, uint64_t *data) { return open_file(0, handle, data); }
bool vnested_inner(uint64_t *handle, uint64_t *data) { return open_file(1, handle, data); }
bool vnested_read(uint64_t handle, uint64_t *data) {
    if (handle < 1 || handle > 2 || !files[handle - 1]) abort();
    unsigned which = (unsigned)handle - 1;
    if (controls[4]) {
        *data = controls[5]; event("read", which, false, true, *data); return false;
    }
    int byte = fgetc(files[which]); if (byte == EOF) abort();
    *data = (uint64_t)byte; event("read", which, true, true, *data); return true;
}
bool vnested_finish(uint64_t handle, uint64_t *data) {
    if (handle < 1 || handle > 2 || !files[handle - 1]) abort();
    unsigned which = (unsigned)handle - 1, control = 6 + 2 * which;
    if (fclose(files[which])) abort();
    files[which] = NULL; ++finalized[which]; *data = controls[control + 1];
    bool ok = !controls[control]; event("close", which, ok, true, *data); return ok;
}
static uint64_t number(const char *arg) {
    char *end; uint64_t value = strtoull(arg, &end, 10);
    if (!*arg || *end || arg[0] == '-') abort();
    return value;
}
int main(int argc, char **argv) {
    if (argc != 15) return 2;
    uint64_t flow = number(argv[1]), value = number(argv[2]);
    for (unsigned i = 0; i < 12; ++i) controls[i] = number(argv[i + 3]);
    uint64_t words[4] = {987654321, 987654322, 987654323, 987654324};
    bool ok = vive_nested(flow, value, words, words + 1, words + 2, words + 3);
    if (!ok) for (unsigned i = 0; i < 4; ++i) if (words[i] != UINT64_C(987654321) + i) return 3;
    printf("{\"status\":\"%s\",\"words\":[", ok ? "returned" : "trap");
    if (ok) for (unsigned i = 0; i < 4; ++i) printf("%s%" PRIu64, i ? "," : "", words[i]);
    printf("],\"events\":[");
    for (unsigned i = 0; i < event_count; ++i) printf("%s\"%s\"", i ? "," : "", events[i]);
    printf("],\"finalizations\":[%u,%u],\"live\":[%s,%s]}\n", finalized[0], finalized[1], files[0] ? "true" : "false", files[1] ? "true" : "false");
    /* Cleanup only after observing leaks; a leaked file cannot become a pass. */
    for (unsigned i = 0; i < 2; ++i) if (files[i]) fclose(files[i]);
    return 0;
}
