/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VP9_WINDOWS_H
#define VIVE_VP9_WINDOWS_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

bool vive_vp9_dxva_picture(uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                           uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t, uint64_t, uint64_t, uint64_t *result);
bool vive_vp9_dxva_segments(uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                            const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                            uint64_t, uint64_t, uint64_t);
bool vive_vp9_dxva_references(uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                              uint64_t, uint64_t *result);
bool ff_vive_vp9_dxva_surface(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *,
                              uint64_t *);
bool vive_vp9_dxva_slice(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *result);
bool vive_vp9_dxva_payload(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t *,
                           uint64_t *);
bool vive_vp9_d3d12_profile(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_vp9_dxva_submit(uint64_t, uint64_t, uint64_t *result);
bool ff_vive_vp9_dxva_map(uint64_t, uint64_t *);
bool ff_vive_vp9_dxva_copy(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_vp9_dxva_unmap(uint64_t, uint64_t *);
bool ff_vive_vp9_dxva_publish(uint64_t, uint64_t, uint64_t *);
#endif
