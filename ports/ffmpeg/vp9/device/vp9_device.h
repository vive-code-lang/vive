/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VP9_DEVICE_H
#define VIVE_VP9_DEVICE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_vp9_device_picture(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                             uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                             uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *,
                             uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_vp9_device_references(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *,
                                size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                                uint64_t);
bool vive_vp9_device_probabilities(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *,
                                   size_t, const uint8_t *, size_t, uint8_t *, size_t, uint8_t *,
                                   size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool vive_vp9_device_segments(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                              uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t,
                              uint64_t);
bool vive_vp9_device_array(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_vp9_nv_start(uint64_t, uint64_t *result);
bool vive_vp9_va_submit(uint64_t, uint64_t, uint64_t *result);
bool vive_vp9_vdp_slice(uint64_t, uint64_t *result);
bool vive_vp9_vdp_profile(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_vp9_nv_open(uint64_t, uint64_t *);
bool ff_vive_vp9_nv_picture(uint64_t);
bool ff_vive_vp9_va_buffer(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vp9_va_cancel(uint64_t);
bool ff_vive_vp9_vdp_append(uint64_t, uint64_t, uint64_t *);
#endif
