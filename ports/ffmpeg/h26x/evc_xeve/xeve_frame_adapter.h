/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_evc_xeve.h>
#include <xeve_config_adapter.h>

typedef struct FFViveXeveFrame {
    AVCodecContext *avctx;
    XeveContext *ctx;
    const AVFrame *in;
    AVPacket *out;
    int *got;
} FFViveXeveFrame;

static FFViveXeveFrame *xeve_frame(uint64_t ref) { return (FFViveXeveFrame *)(uintptr_t)ref; }

bool ff_vive_xeve_frame_state(uint64_t job, uint64_t *mode, uint64_t *input, uint64_t *planes)
{
    FFViveXeveFrame *f = xeve_frame(job);
    *mode = (uint32_t)f->ctx->state;
    *input = f->in != NULL;
    *planes = f->ctx->imgb.np;
    return true;
}
bool ff_vive_xeve_frame_force(uint64_t job, uint64_t *status)
{
    int one = 1, size = sizeof(one);
    *status = (uint32_t)xeve_config(xeve_frame(job)->ctx->id, XEVE_CFG_SET_FORCE_OUT, &one, &size);
    return true;
}
bool ff_vive_xeve_frame_drain(uint64_t job)
{
    xeve_frame(job)->ctx->state = STATE_BUMPING;
    return true;
}
bool ff_vive_xeve_frame_plane(uint64_t job, uint64_t i)
{
    FFViveXeveFrame *f = xeve_frame(job);
    f->ctx->imgb.a[i] = f->in->data[i];
    f->ctx->imgb.s[i] = f->in->linesize[i];
    return true;
}
bool ff_vive_xeve_frame_input_pts(uint64_t job)
{
    FFViveXeveFrame *f = xeve_frame(job);
    f->ctx->imgb.ts[XEVE_TS_PTS] = f->in->pts;
    return true;
}
bool ff_vive_xeve_frame_push(uint64_t job, uint64_t *status)
{
    XeveContext *x = xeve_frame(job)->ctx;
    *status = (uint32_t)xeve_push(x->id, &x->imgb);
    return true;
}
bool ff_vive_xeve_frame_encode(uint64_t job, uint64_t *status, uint64_t *size)
{
    XeveContext *x = xeve_frame(job)->ctx;
    *status = (uint32_t)xeve_encode(x->id, &x->bitb, &x->stat);
    *size = (uint32_t)x->stat.write;
    return true;
}
bool ff_vive_xeve_frame_allocate(uint64_t job, uint64_t size, uint64_t *status)
{
    FFViveXeveFrame *f = xeve_frame(job);
    *status = (uint32_t)ff_get_encode_buffer(f->avctx, f->out, size, 0);
    return true;
}
bool ff_vive_xeve_frame_copy(uint64_t job, uint64_t size)
{
    FFViveXeveFrame *f = xeve_frame(job);
    return vive_evc_xeve_copy(f->ctx->bitb.addr, size, f->out->data, size);
}
bool ff_vive_xeve_frame_times(uint64_t job)
{
    FFViveXeveFrame *f = xeve_frame(job);
    f->out->time_base = (AVRational){ f->ctx->cdsc.param.fps.den, f->ctx->cdsc.param.fps.num };
    f->out->pts = f->ctx->bitb.ts[XEVE_TS_PTS];
    f->out->dts = f->ctx->bitb.ts[XEVE_TS_DTS];
    return true;
}
bool ff_vive_xeve_frame_stats(uint64_t job, uint64_t *type, uint64_t *qp, uint64_t *scale)
{
    XEVE_STAT *s = &xeve_frame(job)->ctx->stat;
    *type = (uint32_t)s->stype;
    *qp = (uint32_t)s->qp;
    *scale = FF_QP2LAMBDA;
    return true;
}
bool ff_vive_xeve_frame_key(uint64_t job)
{
    xeve_frame(job)->out->flags |= AV_PKT_FLAG_KEY;
    return true;
}
bool ff_vive_xeve_frame_add_stats(uint64_t job, uint64_t type, uint64_t quality)
{
    static const enum AVPictureType pic_type[] = { AV_PICTURE_TYPE_B, AV_PICTURE_TYPE_P, AV_PICTURE_TYPE_I };
    ff_encode_add_stats_side_data(xeve_frame(job)->out, (int32_t)quality, NULL, 0, pic_type[type]);
    return true;
}
bool ff_vive_xeve_frame_available(uint64_t job, uint64_t value)
{
    *xeve_frame(job)->got = value;
    return true;
}
bool ff_vive_xeve_frame_note(uint64_t job, uint64_t reason, uint64_t detail)
{
    static const char *const messages[] = {
        "Failed to setup bumping\n", "xeve_push() failed\n", "xeve_encode() failed\n",
        "Unknown slice type\n", "Invalid return value: %d\n", "Udefined encoder state\n"
    };
    av_log(xeve_frame(job)->avctx, AV_LOG_ERROR, messages[reason], (int32_t)detail);
    return true;
}
bool ff_vive_xeve_frame_has(uint64_t job, uint64_t *present)
{
    *present = xeve_frame(job)->ctx->id != NULL;
    return true;
}
bool ff_vive_xeve_frame_delete(uint64_t job)
{
    XeveContext *x = xeve_frame(job)->ctx;
    xeve_delete(x->id);
    x->id = NULL;
    return true;
}
bool ff_vive_xeve_frame_release(uint64_t job)
{
    av_free(xeve_frame(job)->ctx->bitb.addr);
    return true;
}

static int libxeve_encode(AVCodecContext *avctx, AVPacket *avpkt, const AVFrame *frame, int *got_packet)
{
    FFViveXeveFrame f = { avctx, avctx->priv_data, frame, avpkt, got_packet };
    uint64_t status;
    return vive_evc_xeve_frame((uintptr_t)&f, &status) ? (int32_t)status : AVERROR_BUG;
}
static av_cold int libxeve_close(AVCodecContext *avctx)
{
    FFViveXeveFrame f = { .avctx = avctx, .ctx = avctx->priv_data };
    uint64_t status;
    return vive_evc_xeve_close((uintptr_t)&f, &status) ? (int32_t)status : AVERROR_BUG;
}
