/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "avc_cabac_prediction.h"
#include "avc_cabac_intra_prediction_adapter.h"

typedef struct AVCPartitionPrediction {
    const H264Context *h;
    H264SliceContext *sl;
    int error;
} AVCPartitionPrediction;

static inline AVCPartitionPrediction *avc_prediction(uint64_t job)
{
    return (AVCPartitionPrediction *)(uintptr_t)job;
}

bool ff_vive_avcp_prepare(uint64_t job, uint64_t mode)
{
    AVCPartitionPrediction *p = avc_prediction(job);
    fill_decode_caches(p->h, p->sl, mode);
    return true;
}

bool ff_vive_avcp_intra(uint64_t job, uint64_t mode, uint64_t allowed, uint64_t chroma, uint64_t *updated)
{
    AVCPartitionPrediction *p = avc_prediction(job);
    int native_mode = mode;
    int ret = ff_vive_avc_intra_prediction(p->h, p->sl, &native_mode, allowed, chroma);
    if (ret < 0) {
        p->error = ret;
        return false;
    }
    *updated = (uint32_t)native_mode;
    return true;
}

bool ff_vive_avcp_direct(uint64_t job, uint64_t mode, uint64_t *updated)
{
    AVCPartitionPrediction *p = avc_prediction(job);
    int native_mode = mode;
    ff_h264_pred_direct_motion(p->h, p->sl, &native_mode);
    *updated = (uint32_t)native_mode;
    return true;
}

bool ff_vive_avcp_read_sub(uint64_t job, uint64_t b_slice, uint64_t *value)
{
    H264SliceContext *sl = avc_prediction(job)->sl;
    *value = b_slice ? decode_cabac_b_mb_sub_type(sl) : decode_cabac_p_mb_sub_type(sl);
    return true;
}

bool ff_vive_avcp_save_sub(uint64_t job, uint64_t part, uint64_t mode)
{
    avc_prediction(job)->sl->sub_mb_type[part] = mode;
    return true;
}

bool ff_vive_avcp_load_subs(uint64_t job, uint64_t *packed)
{
    const uint16_t *t = avc_prediction(job)->sl->sub_mb_type;
    *packed = (uint64_t)t[0] | (uint64_t)t[1] << 16 | (uint64_t)t[2] << 32 | (uint64_t)t[3] << 48;
    return true;
}

bool ff_vive_avcp_read_ref(uint64_t job, uint64_t list, uint64_t index, uint64_t *reference)
{
    *reference = (uint32_t)decode_cabac_mb_ref(avc_prediction(job)->sl, list, index);
    return true;
}

bool ff_vive_avcp_bad_ref(uint64_t job, uint64_t ref, uint64_t available)
{
    av_log(avc_prediction(job)->h->avctx, AV_LOG_ERROR, "Reference %d >= %d\n", (int)ref, (int)available);
    return true;
}

bool ff_vive_avcp_fill_refs(uint64_t job, uint64_t list, uint64_t at, uint64_t w, uint64_t h,
                            uint64_t value, uint64_t first)
{
    H264SliceContext *sl = avc_prediction(job)->sl;
    return vive_avc_prediction_bytes((uint8_t *)sl->ref_cache[list], sizeof(sl->ref_cache[list]),
                                     at, w, h, value, first);
}

bool ff_vive_avcp_ref_at(uint64_t job, uint64_t list, uint64_t at, uint64_t *value)
{
    *value = (uint64_t)(int64_t)avc_prediction(job)->sl->ref_cache[list][at];
    return true;
}

bool ff_vive_avcp_fill_direct(uint64_t job, uint64_t at, uint64_t value)
{
    H264SliceContext *sl = avc_prediction(job)->sl;
    return vive_avc_prediction_bytes(sl->direct_cache, sizeof(sl->direct_cache), at, 2, 2, value, 0);
}

bool ff_vive_avcp_predict(uint64_t job, uint64_t list, uint64_t index, uint64_t width,
                          uint64_t ref, uint64_t *x, uint64_t *y)
{
    AVCPartitionPrediction *p = avc_prediction(job);
    int mx, my;
    pred_motion(p->h, p->sl, index, width, list, (int)ref, &mx, &my);
    *x = (uint32_t)mx; *y = (uint32_t)my;
    return true;
}

bool ff_vive_avcp_predict_horizontal(uint64_t job, uint64_t list, uint64_t index, uint64_t ref,
                                     uint64_t *x, uint64_t *y)
{
    AVCPartitionPrediction *p = avc_prediction(job);
    int mx, my;
    pred_16x8_motion(p->h, p->sl, index, list, (int)ref, &mx, &my);
    *x = (uint32_t)mx; *y = (uint32_t)my;
    return true;
}

bool ff_vive_avcp_predict_vertical(uint64_t job, uint64_t list, uint64_t index, uint64_t ref,
                                   uint64_t *x, uint64_t *y)
{
    AVCPartitionPrediction *p = avc_prediction(job);
    int mx, my;
    pred_8x16_motion(p->h, p->sl, index, list, (int)ref, &mx, &my);
    *x = (uint32_t)mx; *y = (uint32_t)my;
    return true;
}

bool ff_vive_avcp_differences(uint64_t job, uint64_t list, uint64_t at, uint64_t *left, uint64_t *top)
{
    const H264SliceContext *sl = avc_prediction(job)->sl;
    const uint8_t (*cache)[2] = sl->mvd_cache[list];
    *left = cache[at - 1][0] | cache[at - 1][1] << 8;
    *top  = cache[at - 8][0] | cache[at - 8][1] << 8;
    return true;
}

bool ff_vive_avcp_read_delta(uint64_t job, uint64_t base, uint64_t sum, uint64_t *delta, uint64_t *magnitude)
{
    int absolute = 0;
    *delta = (uint32_t)decode_cabac_mb_mvd(avc_prediction(job)->sl, base, sum, &absolute);
    *magnitude = absolute;
    return true;
}

bool ff_vive_avcp_bad_delta(uint64_t job)
{
    avc_prediction(job)->error = AVERROR_INVALIDDATA;
    return true;
}

bool ff_vive_avcp_fill_vectors(uint64_t job, uint64_t list, uint64_t at, uint64_t w, uint64_t h,
                               uint64_t x, uint64_t y, uint64_t dx, uint64_t dy, uint64_t motion)
{
    H264SliceContext *sl = avc_prediction(job)->sl;
    return vive_avc_prediction_vectors((uint8_t *)sl->mv_cache[list], sizeof(sl->mv_cache[list]),
                                       (uint8_t *)sl->mvd_cache[list], sizeof(sl->mvd_cache[list]),
                                       at, w, h, x, y, dx, dy, HAVE_BIGENDIAN, motion);
}

bool ff_vive_avcp_publish(uint64_t job, uint64_t mode)
{
    AVCPartitionPrediction *p = avc_prediction(job);
    p->h->chroma_pred_mode_table[p->sl->mb_xy] = 0;
    write_back_motion(p->h, p->sl, mode);
    return true;
}

static int ff_vive_avc_prediction(const H264Context *h, H264SliceContext *sl, int *type,
                                  int partition_count, int *dct8x8_allowed)
{
    AVCPartitionPrediction job = { h, sl, -1 };
    uint64_t mode, allowed;
    if (!vive_avc_cabac_prediction((uintptr_t)&job, (uint32_t)*type, partition_count, *dct8x8_allowed,
                                  sl->list_count, sl->ref_count[0], sl->ref_count[1], MB_MBAFF(sl),
                                  sl->slice_type_nos, h->ps.sps->direct_8x8_inference_flag,
                                  h->ps.sps->chroma_format_idc, &mode, &allowed))
        return job.error;
    *type = mode;
    *dct8x8_allowed = allowed;
    return 0;
}
