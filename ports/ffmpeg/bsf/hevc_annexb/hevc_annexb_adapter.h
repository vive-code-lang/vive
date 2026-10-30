/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg hevc_mp4toannexb.c, Copyright (c) 2015 Anton Khirnov. */
#ifdef VIVE_HEVC_ANNEXB_LOCAL
#include VIVE_HEVC_ANNEXB_LOCAL
#else
#include "hevc_annexb_vive.h"
#endif

typedef struct HevcJob {
    AVBSFContext *ctx;
    AVPacket *input, *output;
    uint8_t *header;
} HevcJob;

static HevcJob *hevc_job(uint64_t handle)
{
    return (HevcJob *)(uintptr_t)handle;
}

static bool hevc_status(int status, uint64_t *failure)
{
    if (status >= 0)
        return true;
    *failure = status;
    return false;
}

bool ff_vive_hevc_bad_type(uint64_t raw, uint64_t type)
{
    av_log(hevc_job(raw)->ctx, AV_LOG_ERROR, "Invalid NAL unit type in extradata: %d\n", (int)type);
    return true;
}

bool ff_vive_hevc_grow_header(uint64_t raw, uint64_t at, uint64_t size, uint64_t used, uint64_t *failure)
{
    HevcJob *j = hevc_job(raw);
    uint64_t copied;
    int ret = av_reallocp(&j->header, used + size + 4 + AV_INPUT_BUFFER_PADDING_SIZE);
    if (ret < 0)
        return hevc_status(ret, failure);
    if (!vive_hevc_annexb_emit(j->ctx->par_in->extradata+at, size, NULL, 0,
                              j->header+used, size+4, &copied))
        return hevc_status(AVERROR_BUG, failure);
    memset(j->header+used+copied, 0, AV_INPUT_BUFFER_PADDING_SIZE);
    return true;
}

bool ff_vive_hevc_parse(uint64_t raw, uint64_t *width, uint64_t *size, uint64_t *failure)
{
    AVCodecParameters *par = hevc_job(raw)->ctx->par_in;
    uint64_t status;
    if (!vive_hevc_annexb_config(par->extradata, par->extradata_size, raw, width, size, &status))
        return hevc_status(AVERROR_INVALIDDATA, failure);
    return hevc_status((int)(int64_t)status, failure);
}

bool ff_vive_hevc_install(uint64_t raw, uint64_t width, uint64_t size)
{
    HevcJob *j = hevc_job(raw);
    HEVCBSFContext *s = j->ctx->priv_data;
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

bool ff_vive_hevc_free_header(uint64_t raw)
{
    av_freep(&hevc_job(raw)->header);
    return true;
}

static int hevc_mp4toannexb_init(AVBSFContext *ctx)
{
    uint64_t pass, status;
    if (!vive_hevc_annexb_existing(ctx->par_in->extradata, ctx->par_in->extradata_size, &pass))
        return AVERROR_BUG;
    if (pass) {
        av_log(ctx, AV_LOG_VERBOSE, "The input looks like it is Annex B already\n");
        return 0;
    }
    HevcJob job = { .ctx = ctx };
    return vive_hevc_annexb_install((uintptr_t)&job, &status) ? (int)(int64_t)status : AVERROR_BUG;
}

bool ff_vive_hevc_receive(uint64_t raw, uint64_t *failure)
{
    HevcJob *j = hevc_job(raw);
    return hevc_status(ff_bsf_get_packet(j->ctx,&j->input), failure);
}

bool ff_vive_hevc_forward(uint64_t raw)
{
    HevcJob *j = hevc_job(raw);
    av_packet_move_ref(j->output, j->input);
    return true;
}

bool ff_vive_hevc_grow_packet(uint64_t raw, uint64_t at, uint64_t size, uint64_t extra, uint64_t *failure)
{
    HevcJob *j = hevc_job(raw);
    int old = j->output->size;
    uint64_t written;
    int ret = av_grow_packet(j->output, 4 + size + extra);
    if (ret < 0)
        return hevc_status(ret, failure);
    if (!vive_hevc_annexb_emit(j->input->data + at, size, j->ctx->par_out->extradata, extra,
                              j->output->data + old, 4 + size + extra, &written))
        return hevc_status(AVERROR_INVALIDDATA, failure);
    return true;
}

bool ff_vive_hevc_rewrite(uint64_t raw, uint64_t *failure)
{
    HevcJob *j = hevc_job(raw);
    HEVCBSFContext *s = j->ctx->priv_data;
    uint64_t status;
    if (!vive_hevc_annexb_packet(j->input->data, j->input->size, s->length_size,
                                j->ctx->par_out->extradata_size, raw, &status))
        return hevc_status(AVERROR_INVALIDDATA, failure);
    return hevc_status((int)(int64_t)status, failure);
}

bool ff_vive_hevc_props(uint64_t raw, uint64_t *failure)
{
    HevcJob *j = hevc_job(raw);
    return hevc_status(av_packet_copy_props(j->output,j->input),failure);
}

bool ff_vive_hevc_free_input(uint64_t raw)
{
    av_packet_free(&hevc_job(raw)->input);
    return true;
}

bool ff_vive_hevc_discard(uint64_t raw)
{
    av_packet_unref(hevc_job(raw)->output);
    return true;
}

static int hevc_mp4toannexb_filter(AVBSFContext *ctx, AVPacket *out)
{
    HEVCBSFContext *s = ctx->priv_data;
    HevcJob job = { .ctx=ctx, .output=out };
    uint64_t status;
    return vive_hevc_annexb_filter((uintptr_t)&job, s->extradata_parsed, &status)
           ? (int)(int64_t)status : AVERROR_BUG;
}
