/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MPA_ENTROPY_H
#define VIVE_MPA_ENTROPY_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

typedef struct ViveMpaEntropyHost ViveMpaEntropyHost;
typedef struct ViveMpaEntropyOps {
    int (*seek)(ViveMpaEntropyHost *, int pos);
    void (*switch_reader)(ViveMpaEntropyHost *, int *pos, int *end, int *whole);
    void (*overread)(ViveMpaEntropyHost *, int delta, int end, int whole);
    void (*leftover)(ViveMpaEntropyHost *, int left);
    void (*trace)(ViveMpaEntropyHost *, unsigned book, unsigned region, unsigned count,
                  unsigned offset, uint32_t symbol);
    int (*requant)(ViveMpaEntropyHost *, const uint8_t *quant, int pairs);
} ViveMpaEntropyOps;

struct ViveMpaEntropyHost {
    const ViveMpaEntropyOps *ops;
};

bool vive_mpa_entropy_granule(uint64_t job, const uint8_t *old, size_t old_len,
                             const uint8_t *fresh, size_t fresh_len, const uint8_t *regions,
                             size_t regions_len, uint8_t *quant, size_t quant_len,
                             uint64_t start, uint64_t whole, uint64_t old_bits, uint64_t new_bits,
                             uint64_t extra, uint64_t pending, uint64_t unchecked, uint64_t quad,
                             uint64_t recognition, uint64_t *status);
#endif
