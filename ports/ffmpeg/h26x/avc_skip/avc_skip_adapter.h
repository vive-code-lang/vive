/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_AVC_SKIP_ADAPTER_H
#define VIVE_FFMPEG_AVC_SKIP_ADAPTER_H
#include "vive_avc_skip.h"

/* h264_mvpred.h is instantiated by the CABAC and CAVLC decoders.
 * Retain the originating decoder's statically selected cache services. */
typedef struct FFViveSkipOps {
    void (*neighbours)(const H264Context *, H264SliceContext *, int);
    void (*caches)(const H264Context *, H264SliceContext *, int);
    void (*predict)(const H264Context *, H264SliceContext *);
    void (*writeback)(const H264Context *, H264SliceContext *, int);
} FFViveSkipOps;

typedef struct FFViveSkipContext {
    const H264Context *h;
    H264SliceContext *sl;
    const FFViveSkipOps *ops;
} FFViveSkipContext;

void ff_vive_avcs_publish(const FFViveSkipContext *job, uint32_t kind);

static inline void ff_vive_avc_run_skip(const H264Context *h, H264SliceContext *sl,
                                        const FFViveSkipOps *ops)
{
    FFViveSkipContext job = { h, sl, ops };
    uint64_t kind;
    av_assert0(vive_avc_decode_skip(h->non_zero_count[sl->mb_xy], sizeof(*h->non_zero_count),
                                    (uintptr_t)&job, MB_FIELD(sl),
                                    sl->slice_type_nos == AV_PICTURE_TYPE_B,
                                    sl->direct_spatial_mv_pred, &kind));
    ff_vive_avcs_publish(&job, kind);
}
#endif
