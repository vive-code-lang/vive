/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_WV_PLANES_EXPORTS_H
#define VIVE_WV_PLANES_EXPORTS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_wv_render_planes(uint64_t, uint8_t *, size_t, uint8_t *, size_t,
                           uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_wv_render_pcm(uint64_t, uint64_t, uint64_t *);
bool ff_vive_wv_render_raw(uint64_t, uint64_t, uint64_t *);
bool ff_vive_wv_render_fast(uint64_t, uint64_t, uint64_t *);
bool ff_vive_wv_render_high(uint64_t, uint64_t, uint64_t *);
#endif
