#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern bool vive_mutation(const uint8_t *, size_t, uint8_t *, size_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

int main(int argc, char **argv) {
    if (argc != 4) return 1;
    const size_t n = 65536;
    const bool shifted = atoi(argv[1]) != 0, grow = atoi(argv[2]) != 0;
    const size_t calls = strtoul(argv[3], NULL, 10);
    const size_t prefix = shifted ? 3 : 0, first = shifted ? 1 : 0, stop = shifted ? n-1 : n;
    const size_t requested = grow ? prefix : n+prefix, length = prefix+stop-first;
    const size_t capacity = grow ? length : requested, room = prefix+n+16;
    uint8_t *raw = malloc(n), *out = malloc(room);
    if (!raw || !out || !calls) return 1;
    for (size_t i = 0; i < n; ++i) raw[i] = (uint8_t)('A'+i%23);
    uint64_t digest = 0;
    for (size_t j = 0; j < calls; ++j) {
        uint64_t sample = UINT64_MAX;
        memset(out, 0xa5, room);
        if (!vive_mutation(raw, n, out, room, requested, prefix, first, stop, 0, 0, &sample)) return 2;
        if (sample != 33*length+capacity) return 3;
        digest = sample;
        for (size_t i = 0; i < room; ++i) {
            uint8_t expected = i < prefix ? 'A' : i < length ? (uint8_t)('A'+(first+i-prefix)%23) : 0xa5;
            if (out[i] != expected) return 4;
            digest = 257*digest+out[i];
        }
        for (size_t i = 0; i < n; ++i) if (raw[i] != (uint8_t)('A'+i%23)) return 5;
    }
    // Both checked representations and std::string refuse the invalid source range
    // before the marker and preserve the caller's output.
    uint64_t sample = UINT64_MAX;
    memset(out, 0xa5, room);
    if (vive_mutation(raw, n, out, room, requested, prefix, n, n+1, 0, 0, &sample)) return 6;
    if (sample != UINT64_MAX) return 7;
    for (size_t i = 0; i < room; ++i) if (out[i] != 0xa5) return 8;
    printf("%zu %zu %zu %" PRIu64 "\n", calls, length, capacity, digest);
    free(out);
    free(raw);
    return 0;
}
