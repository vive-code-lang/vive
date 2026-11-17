/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MPA_BLOCKS_H
#define VIVE_MPA_BLOCKS_H
#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>

typedef bool (ViveMpaBlocks)(uint8_t *,size_t,uint8_t *,size_t,uint8_t *,size_t,
                             const uint8_t *,size_t,uint8_t *,size_t,
                             uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);
extern ViveMpaBlocks vive_mpa_blocks_fixed;
extern ViveMpaBlocks vive_mpa_blocks_float;

static inline bool mpa_blocks_run(ViveMpaBlocks *kernel, void *out, void *history, void *input,
                                  const void *windows, int count, int mixed, int block,
                                  int big, int profile, int fused)
{
    uint8_t scratch[144];
    if (count <= 0)
        return true;
    size_t columns=(unsigned)count, last=columns-1;
    size_t hbytes=(last/4)*288+(last%4)*4+276;
    return kernel(input, columns*72, history, hbytes, out, (544+columns)*4,
                  windows, 1280, scratch, sizeof(scratch), columns, !!mixed, block, big, profile, fused);
}
#endif
