/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FF_VIVE_AVC_TRANSFORM_CACHE_ADAPTER_H
#define FF_VIVE_AVC_TRANSFORM_CACHE_ADAPTER_H
#ifdef VIVE_AVC_TRANSFORM_CACHE_LOCAL
#include VIVE_AVC_TRANSFORM_CACHE_LOCAL
#else
#include <vive_avc_transform_cache.h>
#endif

static inline void ff_vive_record_coefficients(const H264Context *h, H264SliceContext *sl)
{
    av_assert0(vive_avc_record_coefficients(sl->non_zero_count_cache, sizeof(sl->non_zero_count_cache),
        h->non_zero_count[sl->mb_xy], sizeof(*h->non_zero_count), h->chroma_y_shift));
}

static inline int ff_vive_sub_transform(const H264Context *h, H264SliceContext *sl)
{
    const uint16_t *m = sl->sub_mb_type;
    uint64_t types = m[0] | ((uint64_t)m[1] << 16) | ((uint64_t)m[2] << 32) | ((uint64_t)m[3] << 48);
    uint64_t allowed;
    av_assert0(vive_avc_sub_transform(types, h->ps.sps->direct_8x8_inference_flag, &allowed));
    return allowed;
}
#endif
