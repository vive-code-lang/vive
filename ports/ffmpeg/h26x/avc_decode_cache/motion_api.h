/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVC_DECODE_MOTION_API_H
#define VIVE_AVC_DECODE_MOTION_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_decode_motion_list(uint8_t *rc, size_t rc_len, uint8_t *mc, size_t mc_len,
                                 uint8_t *dc, size_t dc_len, uint8_t *direct, size_t direct_len,
                                 const uint8_t *neighbors, size_t neighbors_len,
                                 const uint8_t *leftblock, size_t leftblock_len,
                                 const uint8_t *blocks, size_t blocks_len,
                                 const uint8_t *rows, size_t rows_len,
                                 const uint8_t *refs, size_t refs_len,
                                 const uint8_t *vectors, size_t vectors_len,
                                 const uint8_t *deltas, size_t deltas_len,
                                 const uint8_t *flags, size_t flags_len,
                                 uint64_t list, uint64_t kind, uint64_t stride, uint64_t partition,
                                 uint64_t spatial, uint64_t cabac, uint64_t b_slice,
                                 uint64_t mbaff, uint64_t field, uint64_t big);
#endif
#endif
