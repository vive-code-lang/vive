/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_H264_POC_H
#define VIVE_H264_POC_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_h264_poc(const uint8_t *cycle, size_t cycle_bytes, uint8_t *fields, size_t field_bytes,
                   uint64_t big, uint64_t mode, uint64_t frame_bits, uint64_t lsb_bits,
                   uint64_t structure, uint64_t ref, uint64_t number, uint64_t lastnum,
                   uint64_t old_offset, uint64_t lsb, uint64_t old_lsb, uint64_t old_msb,
                   uint64_t msb, uint64_t delta0, uint64_t delta1, uint64_t delta_bottom,
                   uint64_t nonref, uint64_t top_to_bottom, uint64_t *offset,
                   uint64_t *previous, uint64_t *high, uint64_t *picture, uint64_t *valid);
bool vive_h264_profile(uint64_t id, uint64_t flags, uint64_t *profile);
#endif
#endif
