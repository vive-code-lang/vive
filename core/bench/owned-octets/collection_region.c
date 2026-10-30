#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <valgrind/callgrind.h>

#ifdef VIVE_OCTET_COLLECTION
#include "unit.c"
#else
extern bool vive_octet_collections(const uint8_t *, size_t, const uint8_t *, size_t,
                              uint8_t *, size_t, uint64_t *);
#endif

int main(int argc, char **argv) {
    if (argc != 4) return 1;
    unsigned order = (unsigned)strtoul(argv[1], NULL, 10);
    size_t n = strtoul(argv[2], NULL, 10), q = strtoul(argv[3], NULL, 10);
    size_t cap = 2*n + 16*q + 9*(n < 256 ? n : 256);
    uint8_t *keys = malloc(n+1), *queries = malloc(q+1), *frame = malloc(cap+2);
    for (size_t i=0; i<n; ++i) {
        if (order == 0) keys[i] = (uint8_t)i;
        else if (order == 1) keys[i] = (uint8_t)(255-i);
        else if (order == 2) keys[i] = (uint8_t)(37*i+19);
        else keys[i] = (uint8_t)((37*i+19) & 7);
    }
    for (size_t i=0; i<q; ++i) queries[i] = (uint8_t)(53*i+11);
    memset(frame, 165, cap+2);
    uint64_t written = UINT64_MAX;
    CALLGRIND_START_INSTRUMENTATION;
    bool ok = vive_octet_collections(keys, n, queries, q, frame+1, cap, &written);
    CALLGRIND_STOP_INSTRUMENTATION;
    if (!ok || written > cap || frame[0] != 165) return 2;
    for (size_t i=written+1; i<cap+2; ++i) if (frame[i] != 165) return 3;
    printf("%" PRIu64 " ", written);
    for (size_t i=0; i<written; ++i) printf("%02x",frame[i+1]);
    puts("");
    free(frame);
    free(queries);
    free(keys);
    return 0;
}
