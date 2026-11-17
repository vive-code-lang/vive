/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HEVC_INTER_MC_H
#define VIVE_HEVC_INTER_MC_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_hevc_inter_block(uint64_t job, uint64_t x, uint64_t y, uint64_t w, uint64_t h,
                           uint64_t width, uint64_t height, uint64_t chroma, uint64_t hs,
                           uint64_t vs, uint64_t slice, uint64_t wp, uint64_t wbp, uint64_t multiple);
bool vive_hevc_inter_edge(const uint8_t *, size_t, uint8_t *, size_t, uint64_t origin,
                          uint64_t stride, uint64_t pitch, uint64_t x, uint64_t y,
                          uint64_t w, uint64_t h, uint64_t width, uint64_t height, uint64_t shift);
#endif
bool ff_vive_mc_block_vector(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_mc_block_direct(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_mc_block_extend(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t);
bool ff_vive_mc_block_first(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_mc_block_uni(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_mc_block_uni_w(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_mc_block_bi(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_mc_block_bi_w(uint64_t, uint64_t, uint64_t, uint64_t);
#endif
