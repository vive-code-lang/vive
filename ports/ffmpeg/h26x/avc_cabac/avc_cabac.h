/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVC_CABAC_H
#define VIVE_AVC_CABAC_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "avc_cabac_residual.h"
#include "avc_cabac_residual_luma.h"

bool ff_vive_avc_cabac_slice(uint64_t picture, uint64_t address, uint64_t *slice);
bool ff_vive_avc_cabac_type(uint64_t picture, uint64_t address, uint64_t *type);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_cabac_init(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);

#define AVC_CABAC_INPUT const uint8_t *data, size_t size, uint8_t *states, size_t state_bytes, \
                        uint64_t low, uint64_t range, uint64_t end, uint64_t unchecked
#define AVC_CABAC_RESULT uint64_t *next_low, uint64_t *next_range, uint64_t *consumed, uint64_t *value
bool vive_avc_cabac_p_sub(AVC_CABAC_INPUT, AVC_CABAC_RESULT);
bool vive_avc_cabac_b_sub(AVC_CABAC_INPUT, AVC_CABAC_RESULT);
bool vive_avc_cabac_intra4(AVC_CABAC_INPUT, uint64_t prediction, AVC_CABAC_RESULT);
typedef bool FFViveAvcNeighbors(AVC_CABAC_INPUT, uint64_t left, uint64_t top, AVC_CABAC_RESULT);
FFViveAvcNeighbors vive_avc_cabac_chroma_mode, vive_avc_cabac_luma_pattern, vive_avc_cabac_chroma_pattern;
bool vive_avc_cabac_ref(AVC_CABAC_INPUT, uint64_t left, uint64_t top, uint64_t left_direct,
                       uint64_t top_direct, uint64_t b_slice, AVC_CABAC_RESULT);
bool vive_avc_cabac_mvd(AVC_CABAC_INPUT, uint64_t base, uint64_t neighbors,
                       AVC_CABAC_RESULT, uint64_t *magnitude);
bool vive_avc_cabac_field(AVC_CABAC_INPUT, uint64_t field, uint64_t x, uint64_t type,
                         uint64_t neighbor_slice, uint64_t slice, AVC_CABAC_RESULT);
bool vive_avc_cabac_intra_type(AVC_CABAC_INPUT, uint64_t base, uint64_t intra, uint64_t left,
                              uint64_t top, uint64_t stream_offset, AVC_CABAC_RESULT);
bool vive_avc_cabac_skip(AVC_CABAC_INPUT, uint64_t picture_ctx, uint64_t x, uint64_t y,
                        uint64_t xy, uint64_t stride, uint64_t mbaff, uint64_t field,
                        uint64_t field_picture, uint64_t slice, uint64_t b_slice, AVC_CABAC_RESULT);
#undef AVC_CABAC_INPUT
#undef AVC_CABAC_RESULT
#endif
#endif
