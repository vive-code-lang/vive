/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg vvc_mp4toannexb.c, Copyright (c) 2022 Thomas Siedel. */
#ifdef VIVE_VVC_ANNEXB_LOCAL
#include VIVE_VVC_ANNEXB_LOCAL
#else
#include "vvc_annexb_vive.h"
#endif

typedef struct VvcJob {
    AVBSFContext *ctx;
    AVPacket *input, *output;
    uint8_t *header;
} VvcJob;

static VvcJob *vvc_job(uint64_t handle)
{
    return (VvcJob *)(uintptr_t)handle;
}

static bool vvc_status(int status, uint64_t *failure)
{
    if (status >= 0)
        return true;
    *failure = status;
    return false;
}

bool ff_vive_vvc_array(uint64_t raw, uint64_t kind, uint64_t count)
{
    av_log(vvc_job(raw)->ctx, AV_LOG_DEBUG, "nalu_type %d cnt %d\n", (int)kind, (int)count);
    return true;
}

bool ff_vive_vvc_ptl(uint64_t raw, uint64_t format, uint64_t depth, uint64_t constraints,
                     uint64_t profile, uint64_t level, uint64_t flags, uint64_t width,
                     uint64_t height, uint64_t rate)
{
    AVBSFContext *ctx = vvc_job(raw)->ctx;
    av_log(ctx, AV_LOG_DEBUG, "bit_depth_minus8 %d chroma_format_idc %d\n", (int)(depth >> 5), (int)(format & 3));
    av_log(ctx, AV_LOG_DEBUG, "constant_frame_rate %d, ols_idx %d\n", (int)((format >> 2) & 3), (int)(format >> 7));
    av_log(ctx, AV_LOG_DEBUG, "general_profile_idc %d, general_tier_flag %d, general_level_idc %d, num_sublayers %d num_bytes_constraint_info %d\n",
           (int)(profile >> 1), (int)(profile & 1), (int)level, (int)((format >> 4) & 7), (int)constraints);
    av_log(ctx, AV_LOG_DEBUG, "ptl_multi_layer_enabled_flag %d, ptl_frame_only_constraint_flag %d\n",
           (int)((flags >> 6) & 1), (int)(flags >> 7));
    av_log(ctx, AV_LOG_DEBUG, "max_picture_width %d, max_picture_height %d, avg_frame_rate %d\n",
           (int)width, (int)height, (int)rate);
    return true;
}

bool ff_vive_vvc_bad_type(uint64_t raw, uint64_t type)
{
    av_log(vvc_job(raw)->ctx, AV_LOG_ERROR, "Invalid NAL unit type in extradata: %d\n", (int)type);
    return true;
}

bool ff_vive_vvc_grow_header(uint64_t raw, uint64_t at, uint64_t size, uint64_t used, uint64_t *failure)
{
    VvcJob *j = vvc_job(raw);
    uint64_t copied;
    int ret = av_reallocp(&j->header, used + size + 4 + AV_INPUT_BUFFER_PADDING_SIZE);
    if (ret < 0)
        return vvc_status(ret, failure);
    if (!vive_vvc_annexb_emit(j->ctx->par_in->extradata+at, size, NULL, 0,
                              j->header+used, size+4, &copied))
        return vvc_status(AVERROR_BUG, failure);
    memset(j->header+used+copied, 0, AV_INPUT_BUFFER_PADDING_SIZE);
    return true;
}

bool ff_vive_vvc_parse(uint64_t raw, uint64_t *width, uint64_t *size, uint64_t *failure)
{
    AVCodecParameters *par = vvc_job(raw)->ctx->par_in;
    uint64_t status;
    if (!vive_vvc_annexb_config(par->extradata, par->extradata_size, raw, width, size, &status))
        return vvc_status(AVERROR_INVALIDDATA, failure);
    return vvc_status((int)(int64_t)status, failure);
}

bool ff_vive_vvc_install(uint64_t raw, uint64_t width, uint64_t size)
{
    VvcJob *j = vvc_job(raw);
    VVCBSFContext *s = j->ctx->priv_data;
    AVCodecParameters *par = j->ctx->par_out;
    av_freep(&par->extradata);
    par->extradata = j->header;
    par->extradata_size = size;
    j->header = NULL;
    if (!size)
        av_log(j->ctx, AV_LOG_WARNING, "No parameter sets in the extradata\n");
    s->length_size = width;
    s->extradata_parsed = 1;
    return true;
}

bool ff_vive_vvc_free_header(uint64_t raw)
{
    av_freep(&vvc_job(raw)->header);
    return true;
}

static int vvc_mp4toannexb_init(AVBSFContext *ctx)
{
    uint64_t pass, status;
    if (!vive_vvc_annexb_existing(ctx->par_in->extradata, ctx->par_in->extradata_size, &pass))
        return AVERROR_BUG;
    if (pass) {
        av_log(ctx, AV_LOG_VERBOSE, "The input looks like it is Annex B already\n");
        return 0;
    }
    VvcJob job = { .ctx = ctx };
    return vive_vvc_annexb_install((uintptr_t)&job, &status) ? (int)(int64_t)status : AVERROR_BUG;
}

bool ff_vive_vvc_receive(uint64_t raw, uint64_t *failure)
{
    VvcJob *j = vvc_job(raw);
    return vvc_status(ff_bsf_get_packet(j->ctx,&j->input), failure);
}

bool ff_vive_vvc_forward(uint64_t raw)
{
    VvcJob *j = vvc_job(raw);
    av_packet_move_ref(j->output, j->input);
    return true;
}

bool ff_vive_vvc_grow_packet(uint64_t raw, uint64_t at, uint64_t size, uint64_t extra, uint64_t *failure)
{
    VvcJob *j = vvc_job(raw);
    int old = j->output->size;
    uint64_t written;
    int ret = av_grow_packet(j->output, 4 + size + extra);
    if (ret < 0)
        return vvc_status(ret, failure);
    if (!vive_vvc_annexb_emit(j->input->data + at, size, j->ctx->par_out->extradata, extra,
                              j->output->data + old, 4 + size + extra, &written))
        return vvc_status(AVERROR_INVALIDDATA, failure);
    return true;
}

bool ff_vive_vvc_rewrite(uint64_t raw, uint64_t *failure)
{
    VvcJob *j = vvc_job(raw);
    VVCBSFContext *s = j->ctx->priv_data;
    uint64_t status;
    if (!vive_vvc_annexb_packet(j->input->data, j->input->size, s->length_size,
                                j->ctx->par_out->extradata_size, raw, &status))
        return vvc_status(AVERROR_INVALIDDATA, failure);
    return vvc_status((int)(int64_t)status, failure);
}

bool ff_vive_vvc_props(uint64_t raw, uint64_t *failure)
{
    VvcJob *j = vvc_job(raw);
    return vvc_status(av_packet_copy_props(j->output,j->input),failure);
}

bool ff_vive_vvc_free_input(uint64_t raw)
{
    av_packet_free(&vvc_job(raw)->input);
    return true;
}

bool ff_vive_vvc_discard(uint64_t raw)
{
    av_packet_unref(vvc_job(raw)->output);
    return true;
}

static int vvc_mp4toannexb_filter(AVBSFContext *ctx, AVPacket *out)
{
    VVCBSFContext *s = ctx->priv_data;
    VvcJob job = { .ctx=ctx, .output=out };
    uint64_t status;
    return vive_vvc_annexb_filter((uintptr_t)&job, s->extradata_parsed, &status)
           ? (int)(int64_t)status : AVERROR_BUG;
}
