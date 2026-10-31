/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "wv_encode_exports.h"

bool ff_vive_wv_original_resize(uint64_t ctx, uint64_t channel, uint64_t bytes,
                                uint64_t *address, uint64_t *capacity)
{
    WavPackEncodeContext *s = (WavPackEncodeContext *)(uintptr_t)ctx;
    int32_t **slot = channel ? &s->orig_r : &s->orig_l;
    int *slot_size = channel ? &s->orig_r_size : &s->orig_l_size;
    int32_t *plane = *slot;
    unsigned size = *slot_size;
    *slot = NULL;
    *slot_size = 0;
    av_fast_padded_malloc(&plane, &size, bytes);
    *address = (uintptr_t)plane;
    *capacity = size;
    return true;
}

bool ff_vive_wv_original_copy(uint64_t ctx, uint64_t channel, uint64_t address,
                              uint64_t capacity, uint64_t bytes)
{
    WavPackEncodeContext *s = (WavPackEncodeContext *)(uintptr_t)ctx;
    return vive_wv_copy_saved_samples((const uint8_t *)s->samples[channel],
                                      s->samples_size[channel], (uint8_t *)(uintptr_t)address,
                                      capacity, bytes);
}

bool ff_vive_wv_original_keep(uint64_t ctx, uint64_t channel, uint64_t address, uint64_t capacity)
{
    WavPackEncodeContext *s = (WavPackEncodeContext *)(uintptr_t)ctx;
    int32_t **slot = channel ? &s->orig_r : &s->orig_l;
    int *size = channel ? &s->orig_r_size : &s->orig_l_size;
    *slot = (int32_t *)(uintptr_t)address;
    *size = capacity;
    return true;
}

bool ff_vive_wv_original_free(uint64_t address)
{
    av_free((void *)(uintptr_t)address);
    return true;
}
