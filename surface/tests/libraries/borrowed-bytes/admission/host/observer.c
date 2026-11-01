/* Independent read-only guard-page observer; expected answers stay in JSON. */
#define _GNU_SOURCE
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

extern unsigned vive_byte_calls;

#if OUTPUT_WORDS == 1
extern bool vive_window(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
#elif OUTPUT_WORDS == 2
extern bool vive_window(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
#elif OUTPUT_WORDS == 4
extern bool vive_window(const uint8_t *, size_t, uint64_t, uint64_t,
                        uint64_t *, uint64_t *, uint64_t *, uint64_t *);
#else
#error unsupported output count
#endif

int main(int argc, char **argv) {
    if (argc != 5 || (strcmp(argv[4], "left") && strcmp(argv[4], "right") && strcmp(argv[4], "null"))) return 2;
    size_t count = strlen(argv[1])/2, page = (size_t)sysconf(_SC_PAGESIZE);
    if (strlen(argv[1])%2 || count > page || (!strcmp(argv[4], "null") && count)) return 2;
    uint8_t *region = mmap(NULL, 3*page, PROT_NONE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0);
    if (region == MAP_FAILED || mprotect(region+page, page, PROT_READ|PROT_WRITE)) return 3;
    uint8_t *data = region + (!strcmp(argv[4], "left") ? page : 2*page-count);
    for (size_t i=0; i<count; i++) {
        char pair[3] = {argv[1][2*i], argv[1][2*i+1], 0}, *end;
        unsigned long value = strtoul(pair, &end, 16);
        if (*end || value > 255) return 2;
        data[i] = (uint8_t)value;
    }
    if (mprotect(region+page, page, PROT_READ)) return 3;
    char *end1, *end2;
    uint64_t first = strtoull(argv[2], &end1, 10), last = strtoull(argv[3], &end2, 10);
    if (*end1 || *end2 || !*argv[2] || !*argv[3]) return 2;
    const uint8_t *input = !strcmp(argv[4], "null") ? NULL : data;
    uint64_t output[OUTPUT_WORDS];
    for (unsigned i=0; i<OUTPUT_WORDS; i++) output[i] = UINT64_MAX-i;
#if OUTPUT_WORDS == 1
    bool ok = vive_window(input, count, first, last, &output[0]);
#elif OUTPUT_WORDS == 2
    bool ok = vive_window(input, count, first, last, &output[0], &output[1]);
#else
    bool ok = vive_window(input, count, first, last, &output[0], &output[1], &output[2], &output[3]);
#endif
    if (!ok) for (unsigned i=0; i<OUTPUT_WORDS; i++) if (output[i] != UINT64_MAX-i) return 4;
    for (size_t i=0; i<count; i++) {
        char pair[3] = {argv[1][2*i], argv[1][2*i+1], 0};
        if (data[i] != strtoul(pair, NULL, 16)) return 5;
    }
    printf("{\"ok\":%s,\"words\":[", ok ? "true" : "false");
    if (ok) for (unsigned i=0; i<OUTPUT_WORDS; i++) printf("%s%" PRIu64, i ? "," : "", output[i]);
    printf("],\"host_calls\":%u}\n", vive_byte_calls);
    if (munmap(region, 3*page)) return 3;
    return 0;
}
