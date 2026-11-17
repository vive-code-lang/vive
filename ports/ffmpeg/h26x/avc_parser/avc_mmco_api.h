/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_AVC_MMCO_API_H
#define VIVE_FFMPEG_AVC_MMCO_API_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

bool ff_vive_avc_mmco_ref_counts(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *,
                                 uint64_t *, uint64_t *);
bool ff_vive_avc_mmco_weights(uint64_t, uint64_t, uint64_t *);
bool ff_vive_avc_mmco_report(uint64_t, uint64_t, uint64_t);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_mmco_reset(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
#endif
#endif
