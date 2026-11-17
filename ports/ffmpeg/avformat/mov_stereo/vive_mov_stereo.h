/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_MOV_STEREO_H
#define VIVE_FFMPEG_MOV_STEREO_H
#include <stdbool.h>
#include <stdint.h>
bool vive_mov_stereo_read(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_mov_stereo_write_st3d(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_mov_stereo_write_fov(uint64_t, uint64_t, uint64_t);
bool vive_mov_stereo_write_vexu(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_most_u32(uint64_t, uint64_t *);
bool ff_vive_most_tag(uint64_t, uint64_t *);
bool ff_vive_most_byte(uint64_t, uint64_t *);
bool ff_vive_most_skip(uint64_t, uint64_t);
bool ff_vive_most_read_log(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_most_have(uint64_t, uint64_t *);
bool ff_vive_most_new(uint64_t);
bool ff_vive_most_layout(uint64_t, uint64_t);
bool ff_vive_most_eyes(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_most_fov(uint64_t, uint64_t);
bool ff_vive_most_proj(uint64_t, uint64_t, uint64_t *);
bool ff_vive_most_put32(uint64_t, uint64_t);
bool ff_vive_most_put8(uint64_t, uint64_t);
bool ff_vive_most_tell(uint64_t, uint64_t *);
bool ff_vive_most_close(uint64_t, uint64_t, uint64_t *);
bool ff_vive_most_rescale(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_most_write_log(uint64_t, uint64_t, uint64_t);
bool ff_vive_most_put_proj(uint64_t);
#endif
