#ifndef VIVE_VALUES_HASH_H
#define VIVE_VALUES_HASH_H

#include <stdint.h>

/* Fold the words of a typed key in order, then finalize the whole key. */
#define VV_HASH_SEED UINT64_C(14695981039346656037)

static inline uint64_t vv_hash_step(uint64_t h, uint64_t word) {
    return (h ^ word) * UINT64_C(1099511628211);
}

static inline uint64_t vv_hash_finish(uint64_t h) {
    h = (h ^ (h >> 30)) * UINT64_C(13787848793156543929);
    h = (h ^ (h >> 27)) * UINT64_C(10723151780598845931);
    return h ^ (h >> 31);
}

#endif
