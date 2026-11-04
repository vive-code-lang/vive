/* Independent guarded host observer. Literal answers remain in frozen JSON. */
#define _GNU_SOURCE
#include <errno.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#if OUTPUT_WORDS == 1
extern bool vive_position(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#elif OUTPUT_WORDS == 2
extern bool vive_position(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
#else
#error unsupported output count
#endif

static uint64_t trace[64];
static size_t trace_count;
static bool trace_overflow;

bool vive_position_stamp(uint64_t value, uint64_t *result) {
    if (trace_count == 64) trace_overflow = true;
    else trace[trace_count++] = value;
    *result = value == 8 ? 10 : value;
    return value != 7;
}

static bool word(const char *text, uint64_t *value) {
    if (*text < '0' || *text > '9') return false;
    errno = 0;
    char *end;
    unsigned long long parsed = strtoull(text, &end, 10);
    if (*end || errno || parsed > UINT64_MAX) return false;
    *value = (uint64_t)parsed;
    return true;
}

int main(int argc, char **argv) {
    if (argc != 6 || (strcmp(argv[5], "left") && strcmp(argv[5], "right"))) return 2;
    long page_size = sysconf(_SC_PAGESIZE);
    if (page_size <= 0) return 2;
    size_t page = (size_t)page_size, count = strlen(argv[1]) / 2;
    if (strlen(argv[1]) % 2 || count > page) return 2;
    uint64_t inputs[3];
    for (unsigned i = 0; i < 3; ++i) if (!word(argv[i + 2], &inputs[i])) return 2;
    uint8_t *region = mmap(NULL, 3 * page, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (region == MAP_FAILED || mprotect(region + page, page, PROT_READ | PROT_WRITE)) return 3;
    uint8_t *data = region + (!strcmp(argv[5], "left") ? page : 2 * page - count);
    for (size_t i = 0; i < count; ++i) {
        char pair[3] = {argv[1][2 * i], argv[1][2 * i + 1], 0}, *end;
        unsigned long value = strtoul(pair, &end, 16);
        if (*end || value > 255) return 2;
        data[i] = (uint8_t)value;
    }
    if (mprotect(region + page, page, PROT_READ)) return 3;
    uint64_t output[OUTPUT_WORDS];
    for (unsigned i = 0; i < OUTPUT_WORDS; ++i) output[i] = UINT64_MAX - i;
#if OUTPUT_WORDS == 1
    bool ok = vive_position(data, count, inputs[0], inputs[1], inputs[2], &output[0]);
#else
    bool ok = vive_position(data, count, inputs[0], inputs[1], inputs[2], &output[0], &output[1]);
#endif
    if (!ok) for (unsigned i = 0; i < OUTPUT_WORDS; ++i)
        if (output[i] != UINT64_MAX - i) return 4;
    if (trace_overflow) return 6;
    for (size_t i = 0; i < count; ++i) {
        char pair[3] = {argv[1][2 * i], argv[1][2 * i + 1], 0};
        if (data[i] != strtoul(pair, NULL, 16)) return 5;
    }
    printf("{\"ok\":%s,\"words\":[", ok ? "true" : "false");
    if (ok) for (unsigned i = 0; i < OUTPUT_WORDS; ++i)
        printf("%s%" PRIu64, i ? "," : "", output[i]);
    printf("],\"trace\":[");
    for (size_t i = 0; i < trace_count; ++i) printf("%s%" PRIu64, i ? "," : "", trace[i]);
    puts("]}");
    if (munmap(region, 3 * page)) return 3;
    return 0;
}
