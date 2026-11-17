/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AV1_VK_API_H
#define VIVE_AV1_VK_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_av1_vk_depth(uint64_t high, uint64_t twelve, uint64_t *depth);
bool vive_av1_vk_reference_layout(uint64_t grain, uint64_t dedicated, uint64_t layered, uint64_t frame_id,
                                  uint64_t *separate, uint64_t *layer);
bool vive_av1_vk_hints(const uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool vive_av1_vk_segments(const uint8_t *, size_t, uint8_t *, size_t);
bool vive_av1_vk_axis(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                      uint8_t *, size_t, uint64_t shift, uint64_t big);
bool vive_av1_vk_restoration(uint64_t first, uint64_t second, uint64_t third, uint64_t shift, uint64_t uv_shift,
                             uint64_t *a, uint64_t *b, uint64_t *c, uint64_t *luma, uint64_t *chroma, uint64_t *used);
bool vive_av1_vk_references(uint64_t job, const uint8_t *, size_t, uint8_t *, size_t,
                            uint64_t assigned, uint64_t external, uint64_t requested, uint64_t large, uint64_t big,
                            uint64_t *status, uint64_t *count, uint64_t *grain, uint64_t *shift);
bool vive_av1_vk_slice(uint64_t job, uint64_t first, uint64_t last, uint64_t used, uint64_t capacity,
                       uint64_t unsupported, uint64_t *status);
bool vive_av1_vk_end(uint64_t job, uint64_t maintenance, uint64_t session, uint64_t tiles,
                     uint64_t references, uint64_t *status);

bool ff_vive_av1_vk_stored(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_av1_vk_assign(uint64_t, uint64_t);
bool ff_vive_av1_vk_bias(uint64_t, uint64_t);
bool ff_vive_av1_vk_named(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_av1_vk_prepare_ref(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_av1_vk_current(uint64_t, uint64_t, uint64_t *);
bool ff_vive_av1_vk_tile(uint64_t, uint64_t, uint64_t *);
bool ff_vive_av1_vk_inline(uint64_t);
bool ff_vive_av1_vk_params(uint64_t, uint64_t *);
bool ff_vive_av1_vk_collect(uint64_t, uint64_t);
bool ff_vive_av1_vk_submit(uint64_t, uint64_t *);
#endif
