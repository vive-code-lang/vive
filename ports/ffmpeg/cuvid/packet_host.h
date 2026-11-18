/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_cuvid.h"

typedef struct CuvidDeviceJob {
    AVCodecContext *avctx;
} CuvidDeviceJob;

typedef struct CuvidPacket {
    CuvidDeviceJob device;
    const AVPacket *pkt;
} CuvidPacket;

bool ff_vive_cuvid_context(uint64_t handle, uint64_t push, uint64_t *status)
{
    AVCodecContext *avctx = ((CuvidDeviceJob *)(uintptr_t)handle)->avctx;
    CuvidContext *ctx = avctx->priv_data;
    AVCUDADeviceContext *hw = ((AVHWDeviceContext *)ctx->hwdevice->data)->hwctx;
    CUcontext previous;
    int ret = push ? CHECK_CU(ctx->cudl->cuCtxPushCurrent(hw->cuda_ctx)) :
                     CHECK_CU(ctx->cudl->cuCtxPopCurrent(&previous));
    *status = (int64_t)ret;
    return true;
}

bool ff_vive_cuvid_mark_flush(uint64_t handle)
{
    CuvidPacket *job = (CuvidPacket *)(uintptr_t)handle;
    ((CuvidContext *)job->device.avctx->priv_data)->decoder_flushing = 1;
    return true;
}

bool ff_vive_cuvid_parse(uint64_t handle, uint64_t mode, uint64_t *status)
{
    CuvidPacket *job = (CuvidPacket *)(uintptr_t)handle;
    AVCodecContext *avctx = job->device.avctx;
    CuvidContext *ctx = avctx->priv_data;
    CUVIDSOURCEDATAPACKET packet = { 0 };
    if (mode == 2)
        packet.flags = CUVID_PKT_ENDOFSTREAM;
    else {
        packet.payload = job->pkt->data;
        packet.payload_size = job->pkt->size;
        if (mode == 1) {
            packet.flags = CUVID_PKT_TIMESTAMP;
            packet.timestamp = avctx->pkt_timebase.num && avctx->pkt_timebase.den ?
                av_rescale_q(job->pkt->pts, avctx->pkt_timebase, (AVRational){ 1, 10000000 }) : job->pkt->pts;
        }
    }
    *status = (int64_t)CHECK_CU(ctx->cvdl->cuvidParseVideoData(ctx->cuparser, &packet));
    return true;
}

bool ff_vive_cuvid_callback_error(uint64_t handle, uint64_t *status)
{
    AVCodecContext *avctx = ((CuvidDeviceJob *)(uintptr_t)handle)->avctx;
    CuvidContext *ctx = avctx->priv_data;
    if (ctx->internal_error) av_log(avctx, AV_LOG_ERROR, "cuvid decode callback error\n");
    *status = (int64_t)ctx->internal_error;
    return true;
}

static int cuvid_is_buffer_full(AVCodecContext *avctx)
{
    CuvidContext *ctx = avctx->priv_data;
    uint64_t full;
    av_assert0(vive_cuvid_queue_full(av_fifo_can_read(ctx->frame_queue), ctx->cuparseinfo.ulMaxDisplayDelay,
               ctx->nb_surfaces, ctx->deint_mode != cudaVideoDeinterlaceMode_Weave, ctx->drop_second_field, &full));
    return full;
}

static int cuvid_decode_packet(AVCodecContext *avctx, const AVPacket *pkt)
{
    CuvidContext *ctx = avctx->priv_data;
    CuvidPacket job = { { avctx }, pkt };
    uint64_t status;
    av_log(avctx, AV_LOG_TRACE, "cuvid_decode_packet\n");
    av_assert0(vive_cuvid_send((uintptr_t)&job, pkt ? pkt->size : 0, ctx->decoder_flushing,
               cuvid_is_buffer_full(avctx), av_fifo_can_read(ctx->frame_queue), pkt && pkt->pts != AV_NOPTS_VALUE,
               (int64_t)AVERROR_EOF, (int64_t)AVERROR(EAGAIN), &status));
    return (int)(int64_t)status;
}

static int CUDAAPI cuvid_handle_picture_decode(void *opaque, CUVIDPICPARAMS *info)
{
    AVCodecContext *avctx = opaque;
    CuvidContext *ctx = avctx->priv_data;
    uint64_t unused;
    av_log(avctx, AV_LOG_TRACE, "pfnDecodePicture\n");
    av_assert0(vive_cuvid_key((uint8_t *)ctx->key_frame, ctx->nb_surfaces * sizeof(*ctx->key_frame),
                              info->CurrPicIdx, info->intra_pic_flag, 0, HAVE_BIGENDIAN, &unused));
    ctx->internal_error = CHECK_CU(ctx->cvdl->cuvidDecodePicture(ctx->cudecoder, info));
    return ctx->internal_error >= 0;
}

typedef struct CuvidDisplay {
    AVCodecContext *avctx;
    CuvidParsedFrame frame;
} CuvidDisplay;

bool ff_vive_cuvid_queue_field(uint64_t handle, uint64_t deinterlace, uint64_t second)
{
    CuvidDisplay *job = (CuvidDisplay *)(uintptr_t)handle;
    CuvidContext *ctx = job->avctx->priv_data;
    job->frame.is_deinterlacing = deinterlace;
    job->frame.second_field = second;
    if (av_fifo_write(ctx->frame_queue, &job->frame, 1) < 0)
        av_log(job->avctx, AV_LOG_ERROR, "Writing %sframe to fifo failed!\n", deinterlace ? (second ? "second " : "first ") : "");
    return true;
}

static int CUDAAPI cuvid_handle_picture_display(void *opaque, CUVIDPARSERDISPINFO *info)
{
    AVCodecContext *avctx = opaque;
    CuvidContext *ctx = avctx->priv_data;
    CuvidDisplay job = { .avctx = avctx, .frame.dispinfo = *info };
    av_log(avctx, AV_LOG_TRACE, "pfnDisplayPicture\n");
    job.frame.dispinfo.progressive_frame = ctx->progressive_sequence;
    ctx->internal_error = 0;
    av_assert0(vive_cuvid_display((uintptr_t)&job, ctx->deint_mode_current != cudaVideoDeinterlaceMode_Weave,
                                  ctx->drop_second_field));
    return 1;
}
