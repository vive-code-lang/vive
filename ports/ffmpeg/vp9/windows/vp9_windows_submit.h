/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VP9_WINDOWS_SUBMIT_H
#define VIVE_VP9_WINDOWS_SUBMIT_H
#include "vp9_windows.h"

/* The SDK owns the mapping and submission descriptor. Surface drives their
 * lifetime and writes the codec's bitstream and short slice record. */
typedef struct VP9WindowsSubmit {
    AVCodecContext *avctx;
    void *driver;
    int (*map)(struct VP9WindowsSubmit *);
    int (*unmap)(struct VP9WindowsSubmit *);
    int (*publish)(struct VP9WindowsSubmit *, unsigned);
    const uint8_t *source;
    DXVA_Slice_VPx_Short *slice;
    uint8_t *mapped;
    size_t capacity;
    int short_buffer_error;
} VP9WindowsSubmit;

static inline int vp9_windows_submit(VP9WindowsSubmit *op, int padded)
{
    uint64_t status;
    av_assert0(vive_vp9_dxva_submit((uintptr_t)op, padded, &status));
    return (int32_t)(uint32_t)status;
}

static inline int vp9_windows_slice(DXVA_Slice_VPx_Short *slice, const uint8_t **first,
                                    unsigned *bytes, const uint8_t *src, unsigned size)
{
    uint64_t total;
    if (!*first)
        *first = src;
    av_assert0(vive_vp9_dxva_slice((uint8_t *)slice, sizeof(*slice), *bytes, src - *first, size, &total));
    *bytes = total;
    return 0;
}
#endif
