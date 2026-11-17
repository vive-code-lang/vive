/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVC_WRITEBACK_API_H
#define VIVE_AVC_WRITEBACK_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_write_motion_list(uint8_t *r0, size_t n0, uint8_t *r1, size_t n1,
                                uint8_t *r2, size_t n2, uint8_t *r3, size_t n3,
                                uint8_t *mvd, size_t mvd_len, uint8_t *refs, size_t refs_len,
                                const uint8_t *mc, size_t mc_len, const uint8_t *dc, size_t dc_len,
                                const uint8_t *rc, size_t rc_len, uint64_t list, uint64_t kind,
                                uint64_t cabac);
bool vive_avc_write_direct(uint8_t *direct, size_t direct_len, const uint8_t *sub,
                           size_t sub_len, uint64_t kind, uint64_t cabac,
                           uint64_t b_slice, uint64_t big);
#endif
#endif
