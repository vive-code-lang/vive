/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_SPHERE_MUX_H
#define VIVE_FFMPEG_SPHERE_MUX_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_mov_mux_sv3d(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                       uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_mov_mux_projection_tag(uint64_t, uint64_t *);
bool vive_mov_mux_vexu(uint64_t, uint64_t);
bool vive_mkv_mux_projection(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                             uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sphere_mux_tell(uint64_t, uint64_t *);
bool ff_vive_sphere_mux_u32(uint64_t, uint64_t);
bool ff_vive_sphere_mux_end(uint64_t, uint64_t, uint64_t *);
bool ff_vive_sphere_mux_source(uint64_t, uint64_t);
bool ff_vive_sphere_mux_warn(uint64_t, uint64_t);
bool ff_vive_sphere_mux_private(uint64_t, uint64_t, uint64_t);
bool ff_vive_sphere_mux_angle(uint64_t, uint64_t, uint64_t);
bool ff_vive_sphere_mux_mkv_warn(uint64_t, uint64_t);
bool ff_vive_sphere_mux_matrix(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                              uint64_t *, uint64_t *);
bool ff_vive_sphere_mux_atan(uint64_t, uint64_t, uint64_t *);
#endif
