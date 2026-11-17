/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HEVC_BLOCK_SYNTAX_H
#define VIVE_HEVC_BLOCK_SYNTAX_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_hsao_merge(uint64_t, uint64_t *);
bool ff_vive_hsao_kind(uint64_t, uint64_t *);
bool ff_vive_hsao_sign(uint64_t, uint64_t *);
bool ff_vive_hsao_position(uint64_t, uint64_t *);
bool ff_vive_hsao_class(uint64_t, uint64_t *);
bool ff_vive_hsao_abs(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hpcm_mark(uint64_t, uint64_t, uint64_t);
bool ff_vive_hpcm_take(uint64_t, uint64_t);
bool ff_vive_hpcm_boundary(uint64_t);
bool ff_vive_hpcm_open(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hpcm_plane(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_hevc_sao_params(uint64_t job, uint8_t *, size_t, const uint8_t *, size_t,
                          const uint8_t *, size_t, const uint8_t *, size_t, uint64_t chroma,
                          uint64_t depth, uint64_t lscale, uint64_t cscale, uint64_t big,
                          uint64_t abs_at, uint64_t sign_at, uint64_t band_at, uint64_t class_at,
                          uint64_t values_at, uint64_t type_at);
bool vive_hevc_pcm_block(uint64_t job, uint64_t x, uint64_t y, uint64_t log_size,
                         uint64_t chroma, uint64_t hx1, uint64_t hy1, uint64_t hx2, uint64_t hy2,
                         uint64_t luma_depth, uint64_t chroma_depth, uint64_t disabled, uint64_t *status);
bool vive_hevc_mark_bypass(uint64_t job, uint64_t stride, uint64_t x, uint64_t y,
                           uint64_t log_size, uint64_t pu_log, uint64_t width, uint64_t height);
bool vive_hevc_mark_span(uint8_t *dst, size_t size);
#endif
#endif
