/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_AFGS1_SCALING_ABI_H
#define VIVE_FFMPEG_AFGS1_SCALING_ABI_H

#include <stdbool.h>
#include <stdint.h>

bool ff_vive_afgs1_point_count(uint64_t model, uint64_t plane, uint64_t *n);
bool ff_vive_afgs1_set_point_count(uint64_t model, uint64_t plane, uint64_t n);
bool ff_vive_afgs1_point(uint64_t model, uint64_t plane, uint64_t i, uint64_t *x, uint64_t *y);
bool ff_vive_afgs1_set_point(uint64_t model, uint64_t plane, uint64_t i, uint64_t x, uint64_t y);
bool ff_vive_afgs1_chroma_from_luma(uint64_t model, uint64_t enabled);
bool ff_vive_afgs1_inherit_uv_mix(uint64_t model, uint64_t reference, uint64_t plane);

#endif
