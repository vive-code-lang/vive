/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VP9_VULKAN_H
#define VIVE_VP9_VULKAN_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

bool vive_vp9_vk_segments(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                          const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                          uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool vive_vp9_vk_parameters(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                            uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                            uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                            uint64_t *);
bool vive_vp9_vk_start(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t,
                       uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *result);
bool ff_vive_vp9_vk_reference(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vp9_vk_identify(uint64_t, uint64_t);
bool ff_vive_vp9_vk_prepare(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vp9_vk_describe(uint64_t, uint64_t);
bool vive_vp9_vk_finish(uint64_t, uint64_t, uint64_t *result);
bool ff_vive_vp9_vk_bind(uint64_t, uint64_t);
bool ff_vive_vp9_vk_submit(uint64_t, uint64_t *);
#endif
