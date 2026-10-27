/* Independent native observation harness. The provider performs real stdio
 * acquisition/read/close; injected ordinary errors are controlled test inputs. */
#include <stdbool.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern bool vive_exit_policy(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
static FILE *resource;
static uint64_t controls[6];
static char events[8][64];
static unsigned event_count, finalizations;

static void event(const char *name, bool payload, uint64_t value) {
    if (event_count == 8) abort();
    if (payload) snprintf(events[event_count++], 64, "%s:%" PRIu64, name, value);
    else snprintf(events[event_count++], 64, "%s", name);
}

bool vexit_open(uint64_t *handle, uint64_t *data) {
    if (resource) abort();
    if (controls[0]) {
        *data = controls[1]; event("open:err", true, *data); return false;
    }
    resource = tmpfile();
    if (!resource || fputc((int)controls[3], resource) == EOF) abort();
    rewind(resource);
    *handle = 1; *data = 0;
    event("open:ok", false, 0); return true;
}

bool vexit_read(uint64_t handle, uint64_t *data) {
    if (handle != 1 || !resource) abort();
    if (controls[2]) {
        *data = controls[3]; event("read:err", true, *data); return false;
    }
    int byte = fgetc(resource);
    if (byte == EOF) abort();
    *data = (uint64_t)byte;
    event("read:ok", true, *data); return true;
}

bool vexit_close(uint64_t handle, uint64_t *data) {
    if (handle != 1 || !resource) abort();
    if (fclose(resource)) abort();
    resource = NULL;
    ++finalizations;
    *data = controls[4] ? controls[5] : 0;
    event(controls[4] ? "close:err" : "close:ok", controls[4] != 0, *data);
    return controls[4] == 0;
}

static uint64_t number(const char *arg) {
    char *end;
    unsigned long long n = strtoull(arg, &end, 10);
    if (!*arg || *end || arg[0] == '-') abort();
    return (uint64_t)n;
}

int main(int argc, char **argv) {
    if (argc != 9) return 2;
    uint64_t flow = number(argv[1]), value = number(argv[2]);
    for (unsigned i = 0; i < 6; ++i) controls[i] = number(argv[i + 3]);
    if (flow > 4 || value > 63 || controls[0] > 1 || controls[2] > 1 ||
        controls[4] > 1 || controls[1] > 63 || controls[3] > 63 || controls[5] > 63) return 2;
    uint64_t tag = 91, primary = 92, secondary = 93;
    bool ok = vive_exit_policy(flow, value, &tag, &primary, &secondary);
    if (!ok) {
        printf("{\"status\":\"trap\",\"output_unchanged\":%s",
               tag == 91 && primary == 92 && secondary == 93 ? "true" : "false");
    } else {
        const char *variants[] = {"Ok", "Operation", "Cleanup", "Both", "Open"};
        if (tag > 4 || (tag != 3 && secondary != 0)) return 3;
        printf("{\"status\":\"returned\",\"variant\":\"%s\"", variants[tag]);
        if (tag == 3) printf(",\"primary\":%" PRIu64 ",\"secondary\":%" PRIu64, primary, secondary);
        else printf(",\"%s\":%" PRIu64, tag ? "error" : "value", primary);
    }
    printf(",\"events\":[");
    for (unsigned i = 0; i < event_count; ++i) printf("%s\"%s\"", i ? "," : "", events[i]);
    printf("],\"finalizations\":%u,\"live\":%u}\n", finalizations, resource != NULL);
    if (resource) fclose(resource); /* Observed leak stays in the JSON. */
    return 0;
}
