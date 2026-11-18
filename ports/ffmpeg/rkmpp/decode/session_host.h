/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg libavcodec/rkmppdec.c, Copyright (c) 2017 Lionel CHAZALLON.
 */
#include <vive_rkmpp_decode.h>
#include "libavutil/avassert.h"

typedef struct RKDecode {
    AVCodecContext *avctx;
    RKMPPDecoder *decoder;
    AVFrame *out;
    MppPacket packet;
    MppFrame picture;
} RKDecode;

static RKDecode rk_decode_job(AVCodecContext *avctx, AVFrame *frame)
{
    RKMPPDecodeContext *c = avctx->priv_data;
    return (RKDecode){ .avctx = avctx, .decoder = c->decoder, .out = frame };
}

#define RK_JOB RKDecode *j = (RKDecode *)(uintptr_t)handle
#define RK_RESULT(name, expr) \
    bool ff_vive_rkd_##name(uint64_t handle, uint64_t *result) \
    { RK_JOB; *result = (int64_t)(expr); return true; }
#define RK_ACTION(name, expr) \
    bool ff_vive_rkd_##name(uint64_t handle) { RK_JOB; expr; return true; }

static void rkmpp_release_decoder(AVRefStructOpaque unused, void *obj);
static MppCodingType rkmpp_get_codingtype(AVCodecContext *avctx)
{
    switch (avctx->codec_id) {
    case AV_CODEC_ID_H264: return MPP_VIDEO_CodingAVC;
    case AV_CODEC_ID_HEVC: return MPP_VIDEO_CodingHEVC;
    case AV_CODEC_ID_VP8:  return MPP_VIDEO_CodingVP8;
    case AV_CODEC_ID_VP9:  return MPP_VIDEO_CodingVP9;
    default:               return MPP_VIDEO_CodingUnused;
    }
}

bool ff_vive_rkd_alloc(uint64_t handle, uint64_t *ok)
{
    RK_JOB;
    RKMPPDecodeContext *context = j->avctx->priv_data;
    j->decoder = context->decoder = av_refstruct_alloc_ext(sizeof(*j->decoder), 0, NULL, rkmpp_release_decoder);
    *ok = !!j->decoder;
    return true;
}
bool ff_vive_rkd_support(uint64_t handle, uint64_t coding, uint64_t *r)
{
    *r = (int64_t)mpp_check_support_format(MPP_CTX_DEC, coding);
    return true;
}
RK_RESULT(create, mpp_create(&j->decoder->ctx, &j->decoder->mpi))
bool ff_vive_rkd_init(uint64_t handle, uint64_t coding, uint64_t *r)
{
    RK_JOB;
    *r = (int64_t)mpp_init(j->decoder->ctx, MPP_CTX_DEC, coding);
    return true;
}
bool ff_vive_rkd_block(uint64_t handle, uint64_t *r)
{
    RK_JOB;
    RK_S32 mode = MPP_POLL_BLOCK;
    *r = (int64_t)j->decoder->mpi->control(j->decoder->ctx, MPP_SET_OUTPUT_BLOCK, &mode);
    return true;
}
bool ff_vive_rkd_timeout(uint64_t handle, uint64_t milliseconds, uint64_t *r)
{
    RK_JOB;
    RK_S64 timeout = milliseconds;
    *r = (int64_t)j->decoder->mpi->control(j->decoder->ctx, MPP_SET_OUTPUT_BLOCK_TIMEOUT, &timeout);
    return true;
}
RK_RESULT(group, mpp_buffer_group_get_internal(&j->decoder->frame_group, MPP_BUFFER_TYPE_ION))
RK_RESULT(attach, j->decoder->mpi->control(j->decoder->ctx, MPP_DEC_SET_EXT_BUF_GROUP, j->decoder->frame_group))
bool ff_vive_rkd_limit(uint64_t handle, uint64_t frames, uint64_t *r)
{
    RK_JOB; *r = (int64_t)mpp_buffer_group_limit_config(j->decoder->frame_group, 0, frames); return true;
}
bool ff_vive_rkd_first(uint64_t handle, uint64_t enabled)
{
    RK_JOB; j->decoder->first_packet = enabled; return true;
}
RK_RESULT(device, !!(j->decoder->device_ref = av_hwdevice_ctx_alloc(AV_HWDEVICE_TYPE_DRM)))
RK_RESULT(init_device, av_hwdevice_ctx_init(j->decoder->device_ref))
RK_RESULT(reset, j->decoder->mpi->reset(j->decoder->ctx))
RK_ACTION(destroy, mpp_destroy(j->decoder->ctx); j->decoder->ctx = NULL)
RK_ACTION(put_group, mpp_buffer_group_put(j->decoder->frame_group); j->decoder->frame_group = NULL)
RK_ACTION(unref_buffers, av_buffer_unref(&j->decoder->frames_ref); av_buffer_unref(&j->decoder->device_ref))

static int rkmpp_init_decoder(AVCodecContext *avctx)
{
    RKDecode j = rk_decode_job(avctx, NULL);
    uint64_t r;
    avctx->pix_fmt = AV_PIX_FMT_DRM_PRIME;
    av_assert0(vive_rkd_open((uintptr_t)&j, rkmpp_get_codingtype(avctx), AVERROR_UNKNOWN, AVERROR(ENOMEM), &r));
    if ((int)r < 0) av_log(avctx, AV_LOG_ERROR, "Failed to initialize RKMPP decoder.\n");
    return (int)r;
}

static void rkmpp_release_decoder(AVRefStructOpaque unused, void *obj)
{
    RKDecode j = { .decoder = obj };
    av_assert0(vive_rkd_close((uintptr_t)&j, !!j.decoder->mpi, !!j.decoder->frame_group));
}

static int rkmpp_close_decoder(AVCodecContext *avctx)
{
    RKMPPDecodeContext *context = avctx->priv_data;
    av_refstruct_unref(&context->decoder);
    return 0;
}

static void rkmpp_flush(AVCodecContext *avctx)
{
    RKDecode j = rk_decode_job(avctx, NULL);
    av_assert0(vive_rkd_flush((uintptr_t)&j));
}
