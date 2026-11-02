#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include "volume_vive.h"

static uint64_t inplace, disjoint, accepted, refused, viewed_bytes;

bool observed_volume_s16le(uint8_t *data, size_t length, uint64_t gain, uint64_t *written) {
    ++inplace;
    viewed_bytes += length;
    bool ok = vive_volume_s16le(data, length, gain, written);
    accepted += ok;
    refused += !ok;
    return ok;
}

#ifdef DISJOINT
extern bool vive_volume_s16le_copy(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t *);
bool observed_volume_s16le_copy(const uint8_t *src, size_t n, uint8_t *dst, size_t m,
                                uint64_t gain, uint64_t *written) {
    ++disjoint;
    viewed_bytes += n;
    bool ok = vive_volume_s16le_copy(src, n, dst, m, gain, written);
    accepted += ok;
    refused += !ok;
    return ok;
}
#endif

__attribute__((destructor)) static void volume_counts(void) {
    fprintf(stderr, "VOLUME_CALLS %llu %llu %llu %llu %llu\n",
            (unsigned long long)inplace, (unsigned long long)disjoint, (unsigned long long)accepted,
            (unsigned long long)refused, (unsigned long long)viewed_bytes);
}
