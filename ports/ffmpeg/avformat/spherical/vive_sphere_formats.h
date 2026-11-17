/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_SPHERE_FORMATS_H
#define VIVE_FFMPEG_SPHERE_FORMATS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_mov_spherical_sv3d(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_mov_spherical_vexu(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_mov_spherical_xml(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                            uint64_t, uint64_t, uint64_t);
bool vive_mkv_spherical(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                        uint64_t, uint64_t *);
bool ff_vive_sphere_mov_be(uint64_t, uint64_t *);
bool ff_vive_sphere_mov_le(uint64_t, uint64_t *);
bool ff_vive_sphere_mov_byte(uint64_t, uint64_t *);
bool ff_vive_sphere_mov_skip(uint64_t, uint64_t);
bool ff_vive_sphere_mov_log(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sphere_mov_stereo(uint64_t, uint64_t);
bool ff_vive_sphere_mov_put(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                            uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sphere_mkv_log(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sphere_mkv_alloc(uint64_t *, uint64_t *);
bool ff_vive_sphere_mkv_write(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                              uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sphere_mkv_attach(uint64_t, uint64_t, uint64_t);
bool ff_vive_sphere_mkv_drop(uint64_t);
bool ff_vive_sphere_mkv_matrix(uint64_t, uint64_t, uint64_t);
bool ff_vive_sphere_mkv_native_angles(uint64_t, uint64_t);
#endif
