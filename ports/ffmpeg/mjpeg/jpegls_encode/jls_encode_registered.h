/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Adapted from the FFmpeg JPEG-LS encoder, copyright (c) 2003 Michael
 * Niedermayer and (c) 2006 Konstantin Shishkov. */
#include "jls_write_adapter.h"
#include "jls_encode_rows.h"
#include "jls_packet_adapter.h"

bool ff_vive_jls_prepare_encode(uint64_t job, uint64_t depth)
{
    ViveJlsEncoding *e = (ViveJlsEncoding *)(uintptr_t)job;
    JPEGLSContext *ctx = e->avctx->priv_data;
    e->previous = av_mallocz(FFABS(e->frame->linesize[0]));
    if (!e->previous)
        return false;

    init_put_bits(e->bits, ctx->buf, ctx->size);
    e->state->near = ctx->pred;
    e->state->bpp = depth;
    ff_jpegls_reset_coding_parameters(e->state, 0);
    ff_jpegls_init_state(e->state);
    return true;
}

bool ff_vive_jls_release_encode(uint64_t job)
{
    ViveJlsEncoding *e = (ViveJlsEncoding *)(uintptr_t)job;
    av_free(e->previous);
    return true;
}

bool ff_vive_jls_finish_encode(uint64_t job, uint64_t *status)
{
    ViveJlsEncoding *e = (ViveJlsEncoding *)(uintptr_t)job;
    JPEGLSContext *ctx = e->avctx->priv_data;
    *status = (int64_t)jls_encode_packet(e->avctx, e->packet, e->bits, e->state, ctx->comps);
    return true;
}

static int encode_picture_ls(AVCodecContext *avctx, AVPacket *packet,
                             const AVFrame *frame, int *got_packet)
{
    JPEGLSContext *ctx = avctx->priv_data;
    const AVPixFmtDescriptor *layout = av_pix_fmt_desc_get(avctx->pix_fmt);
    JLSState state = { 0 };
    PutBitContext bits;
    ViveJlsEncoding job = { &state, &bits, frame, NULL, avctx, packet };
    uint64_t status;
    if (!vive_jls_encode_image((uintptr_t)&job, avctx->width, avctx->height,
                               ctx->comps, layout->comp[0].step / ctx->comps,
                               layout->comp[0].offset, &status))
        return AVERROR_INVALIDDATA;
    if (!status)
        *got_packet = 1;
    return (int)(int64_t)status;
}

static av_cold int encode_jpegls_init(AVCodecContext *avctx)
{
    JPEGLSContext *ctx = avctx->priv_data;
    const AVPixFmtDescriptor *layout = av_pix_fmt_desc_get(avctx->pix_fmt);
    uint64_t size, status;
    if (!vive_jls_encode_layout(avctx->width, avctx->height, layout->nb_components,
                                FF_INPUT_BUFFER_MIN_SIZE, &size, &status))
        return AVERROR(EINVAL);
    if (status == 1) {
        av_log(avctx, AV_LOG_ERROR, "Dimensions exceeding 65535x65535\n");
        return AVERROR(EINVAL);
    }
    ctx->comps = layout->nb_components;
    if (status)
        return AVERROR(ERANGE);
    ctx->size = size;
    ctx->buf = av_malloc(size + AV_INPUT_BUFFER_PADDING_SIZE);
    return ctx->buf ? 0 : AVERROR(ENOMEM);
}
