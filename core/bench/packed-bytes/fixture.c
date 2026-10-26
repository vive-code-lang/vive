#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>

static uint8_t *wire;
static size_t *starts, used;
static uint8_t prefix[2];

/* Prepare the borrowed wire input before the clock and allocator hooks start. */
static void release_input(void) { free(starts); free(wire); }
bool packed_prepare(uint64_t n, uint64_t mode) {
    if (n > 65536) return false;
    wire = malloc(32*n + 1);
    starts = malloc((n + 1)*sizeof(*starts));
    atexit(release_input);
    if (!wire || !starts) return false;
    used = 0;
    for (uint64_t i = 0; i < n; ++i) {
        uint32_t rank = mode & 1 ? ((i*2654435761 + 109) & (n-1)) : i;
        size_t at = used++;
        starts[i] = at;
        wire[used++] = 't';
        wire[used++] = rank >> 8;
        if (mode & 2)
            for (unsigned j = 0; j < 16; ++j) wire[used++] = j & 1 ? 255 : 0;
        for (unsigned j = 0; j < 4; ++j) wire[used++] = rank >> (24 - 8*j);
        for (unsigned j = 0; j <= (rank & 3); ++j) wire[used++] = rank + j*31;
        wire[at] = used - at - 1;
    }
    prefix[0] = 't';
    prefix[1] = n ? (n-1) >> 9 : 0;
    return true;
}

#ifdef PAIRS
extern bool vive_packed_pair(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool packed_run(uint64_t n, uint64_t mode, uint64_t *out) {
    (void)mode;
    uint64_t h = 0;
    for (uint64_t i = 0; i < n; ++i) {
        size_t a = starts[i], b = starts[i+1 < n ? i+1 : 0];
        uint64_t v;
        if (!vive_packed_pair(wire, used, a+1, wire[a], b+1, wire[b], &v)) return false;
        h = h*33 + v;
    }
    *out = h;
    return true;
}
#else
extern bool vive_packed_index(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t *);
bool packed_run(uint64_t n, uint64_t mode, uint64_t *out) {
    return vive_packed_index(wire, used, prefix, mode & 4 ? 1 : 2, mode & 4 ? n : 64, out);
}
#endif
