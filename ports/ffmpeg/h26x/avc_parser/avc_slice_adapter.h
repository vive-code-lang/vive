/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg's parser structs and bit-reader ABI. Picture policy lives in slice.vive. */
#include "avc_slice_api.h"

typedef struct AVCSliceArgs {
    AVCodecParserContext *parser;
    AVCodecContext *codec;
    H264ParseContext *priv;
    H2645NAL *nal;
} AVCSliceArgs;

static inline AVCSliceArgs *avc_slice_args(uint64_t ctx)
{
    return (AVCSliceArgs *)(uintptr_t)ctx;
}

bool vaps_idr_reset(uint64_t ctx)
{
    AVCSliceArgs *args = avc_slice_args(ctx);
    H264POCContext *p = &args->priv->poc;
    args->parser->key_frame = 1;
    p->prev_frame_num = p->prev_frame_num_offset = p->prev_poc_msb = p->prev_poc_lsb = 0;
    return true;
}

#define AVC_SLICE_READER(name, op) \
bool vaps_##name(uint64_t ctx, uint64_t *value) \
{ \
    *value = op(&avc_slice_args(ctx)->nal->gb); \
    return true; \
}
AVC_SLICE_READER(ue_long, get_ue_golomb_long)
AVC_SLICE_READER(ue31, get_ue_golomb_31)
AVC_SLICE_READER(ue, get_ue_golomb)
AVC_SLICE_READER(se, get_se_golomb)
#undef AVC_SLICE_READER

bool vaps_bits(uint64_t ctx, uint64_t count, uint64_t *value)
{
    *value = get_bits(&avc_slice_args(ctx)->nal->gb, count);
    return true;
}

bool vaps_picture_type(uint64_t ctx, uint64_t kind, uint64_t key)
{
    AVCodecParserContext *s = avc_slice_args(ctx)->parser;
    s->pict_type = kind;
    s->key_frame = key;
    return true;
}

bool vaps_pps_range_error(uint64_t ctx, uint64_t id)
{
    av_log(avc_slice_args(ctx)->codec, AV_LOG_ERROR, "pps_id %u out of range\n", (unsigned)id);
    return true;
}

bool vaps_select_pps(uint64_t ctx, uint64_t id)
{
    AVCSliceArgs *args = avc_slice_args(ctx);
    H264ParamSets *ps = &args->priv->ps;
    if (!ps->pps_list[id]) {
        av_log(args->codec, AV_LOG_ERROR, "non-existing PPS %u referenced\n", (unsigned)id);
        return false;
    }
    av_refstruct_replace(&ps->pps, ps->pps_list[id]);
    ps->sps = ps->pps->sps;
    return true;
}

bool vaps_coding(uint64_t ctx, uint64_t *mbw, uint64_t *mbh, uint64_t *left,
                 uint64_t *right, uint64_t *top, uint64_t *bottom, uint64_t *depth,
                 uint64_t *chroma, uint64_t *framebits, uint64_t *frameonly,
                 uint64_t *refs, uint64_t *listrefs)
{
    H264ParamSets *ps = &avc_slice_args(ctx)->priv->ps;
    const SPS *s = ps->sps;
    *mbw = s->mb_width;
    *mbh = s->mb_height;
    *left = s->crop_left;
    *right = s->crop_right;
    *top = s->crop_top;
    *bottom = s->crop_bottom;
    *depth = s->bit_depth_luma;
    *chroma = s->chroma_format_idc;
    *framebits = s->log2_max_frame_num;
    *frameonly = s->frame_mbs_only_flag;
    *refs = s->ref_frame_count;
    *listrefs = ps->pps->ref_count[0];
    return true;
}

bool vaps_image(uint64_t ctx, uint64_t number, uint64_t cw, uint64_t ch, uint64_t w,
                uint64_t h, uint64_t fmt, uint64_t key)
{
    static const enum AVPixelFormat formats[] = {
        AV_PIX_FMT_NONE, AV_PIX_FMT_YUV420P, AV_PIX_FMT_YUV422P, AV_PIX_FMT_YUV444P,
        AV_PIX_FMT_YUV420P9, AV_PIX_FMT_YUV422P9, AV_PIX_FMT_YUV444P9,
        AV_PIX_FMT_YUV420P10, AV_PIX_FMT_YUV422P10, AV_PIX_FMT_YUV444P10,
    };
    AVCSliceArgs *args = avc_slice_args(ctx);
    AVCodecParserContext *s = args->parser;
    const SPS *sps = args->priv->ps.sps;
    args->priv->poc.frame_num = number;
    s->key_frame = key;
    s->coded_width = cw;
    s->coded_height = ch;
    s->width = w;
    s->height = h;
    s->format = formats[fmt];
    args->codec->profile = ff_h264_get_profile(sps);
    args->codec->level = sps->level_idc;
    return true;
}

bool vaps_poc_inputs(uint64_t ctx, uint64_t *mode, uint64_t *width, uint64_t *present,
                     uint64_t *zero, uint64_t *lsb, uint64_t *lower, uint64_t *d0, uint64_t *d1)
{
    H264ParseContext *p = avc_slice_args(ctx)->priv;
    *mode = p->ps.sps->poc_type;
    *width = p->ps.sps->log2_max_poc_lsb;
    *present = p->ps.pps->pic_order_present;
    *zero = p->ps.sps->delta_pic_order_always_zero_flag;
    *lsb = p->poc.poc_lsb;
    *lower = p->poc.delta_poc_bottom;
    *d0 = p->poc.delta_poc[0];
    *d1 = p->poc.delta_poc[1];
    return true;
}

bool vaps_compute_poc(uint64_t ctx, uint64_t structure, uint64_t lsb, uint64_t lower,
                      uint64_t d0, uint64_t d1, uint64_t *top, uint64_t *bottom,
                      uint64_t *msb, uint64_t *frameoffset)
{
    AVCSliceArgs *args = avc_slice_args(ctx);
    H264ParseContext *p = args->priv;
    int field_poc[2] = { INT_MAX, INT_MAX };
    p->picture_structure = structure;
    p->poc.poc_lsb = lsb;
    p->poc.delta_poc_bottom = lower;
    p->poc.delta_poc[0] = d0;
    p->poc.delta_poc[1] = d1;
    if (ff_h264_init_poc(field_poc, &args->parser->output_picture_number, p->ps.sps,
                         &p->poc, p->picture_structure, args->nal->ref_idc) < 0)
        return false;
    *top = field_poc[0];
    *bottom = field_poc[1];
    *msb = p->poc.poc_msb;
    *frameoffset = p->poc.frame_num_offset;
    return true;
}

bool vaps_mmco(uint64_t ctx, uint64_t *reset)
{
    AVCSliceArgs *args = avc_slice_args(ctx);
    int ret = scan_mmco_reset(args->parser, &args->nal->gb, args->codec);
    if (ret < 0)
        return false;
    *reset = ret;
    return true;
}

bool vaps_previous_frame(uint64_t ctx, uint64_t number, uint64_t offset)
{
    H264POCContext *p = &avc_slice_args(ctx)->priv->poc;
    p->prev_frame_num = number;
    p->prev_frame_num_offset = offset;
    return true;
}

bool vaps_previous_ref(uint64_t ctx, uint64_t msb, uint64_t lsb)
{
    H264POCContext *p = &avc_slice_args(ctx)->priv->poc;
    p->prev_poc_msb = msb;
    p->prev_poc_lsb = lsb;
    return true;
}

bool vaps_timing_present(uint64_t ctx, uint64_t *present)
{
    *present = avc_slice_args(ctx)->priv->sei.picture_timing.present;
    return true;
}

bool vaps_process_timing(uint64_t ctx)
{
    AVCSliceArgs *args = avc_slice_args(ctx);
    return ff_h264_sei_process_picture_timing(&args->priv->sei.picture_timing,
                                              args->priv->ps.sps, args->codec) >= 0;
}

bool vaps_clear_timing(uint64_t ctx)
{
    AVCSliceArgs *args = avc_slice_args(ctx);
    av_log(args->codec, AV_LOG_ERROR, "Error processing the picture timing SEI\n");
    args->priv->sei.picture_timing.present = 0;
    return true;
}

bool vaps_presentation_inputs(uint64_t ctx, uint64_t *specified, uint64_t *timing,
                              uint64_t *lastnum, uint64_t *laststruct)
{
    H264ParseContext *p = avc_slice_args(ctx)->priv;
    *specified = p->ps.sps->pic_struct_present_flag && p->sei.picture_timing.present;
    *timing = p->sei.picture_timing.pic_struct;
    *lastnum = p->last_frame_num;
    *laststruct = p->last_picture_structure;
    return true;
}

bool vaps_presentation(uint64_t ctx, uint64_t repeat, uint64_t structure, uint64_t order)
{
    AVCodecParserContext *s = avc_slice_args(ctx)->parser;
    s->repeat_pict = repeat;
    s->picture_structure = structure;
    s->field_order = order;
    return true;
}

bool vaps_previous_field(uint64_t ctx, uint64_t number, uint64_t structure)
{
    H264ParseContext *p = avc_slice_args(ctx)->priv;
    p->last_frame_num = number;
    p->last_picture_structure = structure;
    return true;
}

bool vaps_clock_inputs(uint64_t ctx, uint64_t *present, uint64_t *tick,
                       uint64_t *scale, uint64_t *build)
{
    H264ParseContext *p = avc_slice_args(ctx)->priv;
    *present = p->ps.sps->timing_info_present_flag;
    *tick = p->ps.sps->num_units_in_tick;
    *scale = p->ps.sps->time_scale;
    *build = (uint32_t)p->sei.common.unregistered.x264_build;
    return true;
}

bool vaps_frame_rate(uint64_t ctx, uint64_t numerator, uint64_t denominator)
{
    AVRational *rate = &avc_slice_args(ctx)->codec->framerate;
    av_reduce(&rate->den, &rate->num, numerator, denominator, 1 << 30);
    return true;
}

static int avc_parse_slice(AVCodecParserContext *s, AVCodecContext *avctx, H2645NAL *nal)
{
    H264ParseContext *p = s->priv_data;
    AVCSliceArgs args = { s, avctx, p, nal };
    return vive_avc_parse_slice((uintptr_t)&args, nal->type == H264_NAL_IDR_SLICE,
                                nal->ref_idc, p->sei.recovery_point.recovery_frame_cnt >= 0) ? 0 : -1;
}
