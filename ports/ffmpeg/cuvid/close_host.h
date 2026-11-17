/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_cuvid_free_queue(uint64_t handle, uint64_t *has_device, uint64_t *parser, uint64_t *decoder)
{
    AVCodecContext *avctx = (AVCodecContext *)(uintptr_t)handle;
    CuvidContext *ctx = avctx->priv_data;
    AVHWDeviceContext *device = ctx->hwdevice ? (AVHWDeviceContext *)ctx->hwdevice->data : NULL;
    AVCUDADeviceContext *hw = device ? device->hwctx : NULL;
    av_fifo_freep2(&ctx->frame_queue);
    *has_device = hw && hw->cuda_ctx && ctx->cudl;
    *parser = !!ctx->cuparser; *decoder = !!ctx->cudecoder;
    return true;
}

bool ff_vive_cuvid_close_context(uint64_t handle, uint64_t push)
{
    AVCodecContext *avctx = (AVCodecContext *)(uintptr_t)handle;
    CuvidContext *ctx = avctx->priv_data;
    AVCUDADeviceContext *hw = ((AVHWDeviceContext *)ctx->hwdevice->data)->hwctx;
    CUcontext previous;
    if (push) ctx->cudl->cuCtxPushCurrent(hw->cuda_ctx);
    else ctx->cudl->cuCtxPopCurrent(&previous);
    return true;
}

bool ff_vive_cuvid_close_handle(uint64_t handle, uint64_t parser)
{
    AVCodecContext *avctx = (AVCodecContext *)(uintptr_t)handle;
    CuvidContext *ctx = avctx->priv_data;
    if (parser) ctx->cvdl->cuvidDestroyVideoParser(ctx->cuparser);
    else ctx->cvdl->cuvidDestroyDecoder(ctx->cudecoder);
    return true;
}

bool ff_vive_cuvid_release_refs(uint64_t handle)
{
    AVCodecContext *avctx = (AVCodecContext *)(uintptr_t)handle;
    CuvidContext *ctx = avctx->priv_data;
    ctx->cudl = NULL;
    av_buffer_unref(&ctx->hwframe); av_buffer_unref(&ctx->hwdevice);
    av_freep(&ctx->key_frame); av_freep(&ctx->cuparse_ext);
    cuvid_free_functions(&ctx->cvdl);
    return true;
}

static av_cold int cuvid_decode_end(AVCodecContext *avctx)
{
    av_assert0(vive_cuvid_close((uintptr_t)avctx));
    return 0;
}
