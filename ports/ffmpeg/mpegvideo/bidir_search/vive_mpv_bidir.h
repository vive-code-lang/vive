/* SPDX-License-Identifier: LGPL-2.1-or-later */
#pragma once
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
bool ff_vive_me_bidir_predict(uint64_t job,uint64_t quarter,uint64_t avg,uint64_t table,
                              uint64_t phase,uint64_t x,uint64_t y,uint64_t height);
bool ff_vive_me_bidir_distortion(uint64_t job,uint64_t size,uint64_t height,uint64_t *score);
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_mpv_me_bidir_candidates(uint64_t depth,uint64_t *count);
bool vive_mpv_me_bidir(uint64_t job,const uint8_t *forward,size_t forward_len,const uint8_t *backward,
                       size_t backward_len,uint8_t *seen,size_t seen_len,uint64_t count,
                       uint64_t quarter,uint64_t shift,uint64_t penalty,uint64_t xmin,uint64_t xmax,
                       uint64_t ymin,uint64_t ymax,uint64_t fx,uint64_t fy,uint64_t bx,uint64_t by,
                       uint64_t px,uint64_t py,uint64_t tx,uint64_t ty,uint64_t *out_fx,
                       uint64_t *out_fy,uint64_t *out_bx,uint64_t *out_by,uint64_t *score);
#endif
