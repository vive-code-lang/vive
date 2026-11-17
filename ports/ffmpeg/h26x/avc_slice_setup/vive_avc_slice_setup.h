/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_AVC_SLICE_SETUP_H
#define VIVE_FFMPEG_AVC_SLICE_SETUP_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_slice_scan(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_avc_slice_implicit(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
bool vvas_reset_weight_flags(uint64_t);
bool vvas_weighted_mode(uint64_t, uint64_t, uint64_t);
bool vvas_disable_weights(uint64_t);
bool vvas_current_position(uint64_t, uint64_t, uint64_t *);
bool vvas_reference_position(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vvas_long_reference(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vvas_put_weight(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
