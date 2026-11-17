/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_AVC_REF_WEIGHTS_H
#define VIVE_FFMPEG_AVC_REF_WEIGHTS_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

bool ff_vive_ref_overflow(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_weight_denominator(uint64_t, uint64_t, uint64_t);
bool ff_vive_weight_bad_denom(uint64_t, uint64_t, uint64_t);
bool ff_vive_weight_clear_flags(uint64_t, uint64_t);
bool ff_vive_weight_flag(uint64_t, uint64_t, uint64_t);
bool ff_vive_weight_finish(uint64_t, uint64_t, uint64_t);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_ref_counts(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *,
                         uint64_t *, uint64_t *, uint64_t *);
bool vive_avc_ref_weights(const uint8_t *, size_t, uint64_t, uint8_t *, size_t, uint8_t *, size_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t *, uint64_t *);
#endif
#endif
