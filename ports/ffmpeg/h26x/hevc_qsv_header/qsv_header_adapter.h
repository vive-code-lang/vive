/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_hevc_qsv_header.h>

typedef struct ViveQSVHeader {
    AVCodecContext *ctx;
    H2645RBSP storage;
    H2645NAL nal;
    GetBitContext bits;
    HEVCSPS sps;
    HEVCVPS vps;
} ViveQSVHeader;

static inline ViveQSVHeader *qsv_header_job(uint64_t handle)
{
    return (ViveQSVHeader *)(uintptr_t)handle;
}

bool ff_vive_qsv_reserve_rbsp(uint64_t job, uint64_t size, uint64_t *allocated)
{
    H2645RBSP *s = &qsv_header_job(job)->storage;
    av_fast_padded_malloc(&s->rbsp_buffer, &s->rbsp_buffer_alloc_size, size);
    *allocated = s->rbsp_buffer != NULL;
    return true;
}

bool ff_vive_qsv_extract_rbsp(uint64_t job, uint64_t offset, uint64_t size, uint64_t *result)
{
    ViveQSVHeader *j = qsv_header_job(job);
    *result = (int64_t)ff_h2645_extract_rbsp(j->ctx->extradata + offset, (int)size,
                                            &j->storage, &j->nal, 1);
    return true;
}

bool ff_vive_qsv_sps_cursor(uint64_t job, uint64_t *result, uint64_t *header)
{
    ViveQSVHeader *j = qsv_header_job(job);
    int ret = init_get_bits8(&j->bits, j->nal.data, j->nal.size);
    *result = (int64_t)ret;
    *header = ret < 0 ? 0 : get_bits(&j->bits, 16);
    return true;
}

bool ff_vive_qsv_parse_sps(uint64_t job, uint64_t *result)
{
    ViveQSVHeader *j = qsv_header_job(job);
    unsigned id;
    *result = (int64_t)ff_hevc_parse_sps(&j->sps, &j->bits, &id, 0, 0, NULL, j->ctx);
    return true;
}

bool ff_vive_qsv_release_rbsp(uint64_t job)
{
    av_freep(&qsv_header_job(job)->storage.rbsp_buffer);
    return true;
}

bool ff_vive_qsv_sps_layers(uint64_t job, uint64_t *count, uint64_t *nested, uint64_t *entries)
{
    const HEVCSPS *s = &qsv_header_job(job)->sps;
    *count = s->max_sub_layers;
    *nested = s->temporal_id_nesting;
    *entries = FF_ARRAY_ELEMS(s->temporal_layer);
    return true;
}

bool ff_vive_qsv_vps_layers(uint64_t job, uint64_t layers, uint64_t sublayers,
                            uint64_t nested, uint64_t all, uint64_t sets)
{
    HEVCVPS *v = &qsv_header_job(job)->vps;
    v->vps_max_layers = layers;
    v->vps_max_sub_layers = sublayers;
    v->vps_temporal_id_nesting_flag = nested;
    v->vps_sub_layer_ordering_info_present_flag = all;
    v->vps_num_layer_sets = sets;
    return true;
}

bool ff_vive_qsv_copy_ptl(uint64_t job)
{
    ViveQSVHeader *j = qsv_header_job(job);
    j->vps.ptl = j->sps.ptl;
    return true;
}

bool ff_vive_qsv_sps_layer(uint64_t job, uint64_t i, uint64_t *buffering,
                           uint64_t *reorders, uint64_t *latency)
{
    const HEVCSPS *s = &qsv_header_job(job)->sps;
    *buffering = s->temporal_layer[i].max_dec_pic_buffering;
    *reorders = s->temporal_layer[i].num_reorder_pics;
    *latency = s->temporal_layer[i].max_latency_increase;
    return true;
}

bool ff_vive_qsv_vps_layer(uint64_t job, uint64_t i, uint64_t buffering,
                           uint64_t reorders, uint64_t latency)
{
    HEVCVPS *v = &qsv_header_job(job)->vps;
    v->vps_max_dec_pic_buffering[i] = buffering;
    v->vps_num_reorder_pics[i] = reorders;
    v->vps_max_latency_increase[i] = latency;
    return true;
}

bool ff_vive_qsv_sps_time(uint64_t job, uint64_t *enabled, uint64_t *units, uint64_t *scale,
                          uint64_t *proportional, uint64_t *ticks_minus1)
{
    const VUI *v = &qsv_header_job(job)->sps.vui;
    *enabled = v->vui_timing_info_present_flag;
    *units = v->vui_num_units_in_tick;
    *scale = v->vui_time_scale;
    *proportional = v->vui_poc_proportional_to_timing_flag;
    *ticks_minus1 = v->vui_num_ticks_poc_diff_one_minus1;
    return true;
}

bool ff_vive_qsv_vps_time(uint64_t job, uint64_t enabled, uint64_t units, uint64_t scale,
                          uint64_t proportional, uint64_t ticks, uint64_t hrd)
{
    HEVCVPS *v = &qsv_header_job(job)->vps;
    v->vps_timing_info_present_flag = enabled;
    v->vps_num_units_in_tick = units;
    v->vps_time_scale = scale;
    v->vps_poc_proportional_to_timing_flag = proportional;
    v->vps_num_ticks_poc_diff_one = ticks;
    v->vps_num_hrd_parameters = hrd;
    return true;
}

bool ff_vive_qsv_write_vps(uint64_t job, uint8_t *dst, size_t size, uint64_t *result)
{
    ViveQSVHeader *j = qsv_header_job(job);
    *result = (int64_t)ff_hevc_encode_nal_vps(&j->vps, j->sps.vps_id, dst, size);
    return true;
}

static int ff_vive_qsv_header(AVCodecContext *ctx)
{
    ViveQSVHeader job = { .ctx = ctx };
    uint8_t rbsp[128], nal[128];
    uint64_t code, detail;
    if (!vive_hevc_qsv_header((uintptr_t)&job, ctx->extradata_size, rbsp, sizeof(rbsp),
                              nal, sizeof(nal), &code, &detail))
        return AVERROR_INVALIDDATA;
    switch (code) {
    case 0: break;
    case 1: av_log(ctx, AV_LOG_ERROR, "No extradata returned from libmfx\n"); return AVERROR_UNKNOWN;
    case 2: return AVERROR(ENOMEM);
    case 3: av_log(ctx, AV_LOG_ERROR, "Error unescaping the SPS buffer\n"); return (int)detail;
    case 4: return (int)detail;
    case 5: av_log(ctx, AV_LOG_ERROR, "Unexpected NAL type in the extradata: %d\n", (int)detail);
            return AVERROR_INVALIDDATA;
    case 6: av_log(ctx, AV_LOG_ERROR, "Error parsing the SPS\n"); return (int)detail;
    default: av_log(ctx, AV_LOG_ERROR, "Error writing the VPS\n"); return (int)detail;
    }
    size_t size = detail + ctx->extradata_size;
    uint8_t *replacement = av_mallocz(size + AV_INPUT_BUFFER_PADDING_SIZE);
    if (!replacement)
        return AVERROR(ENOMEM);
    if (!vive_hevc_qsv_prepend(nal, detail, ctx->extradata, ctx->extradata_size, replacement, size)) {
        av_free(replacement);
        return AVERROR_INVALIDDATA;
    }
    av_freep(&ctx->extradata);
    ctx->extradata = replacement;
    ctx->extradata_size = size;
    return 0;
}
