/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FF_VIVE_AVC_MVPRED_H
#define FF_VIVE_AVC_MVPRED_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_predict_vector(const uint8_t *, size_t, uint8_t *, size_t,
    const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
    const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
    uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
    uint64_t, uint64_t *);
bool vive_avc_predict_pskip(uint8_t *, size_t, uint8_t *, size_t, const uint8_t *, size_t,
    const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
    const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
#endif
