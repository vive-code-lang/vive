/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct CuvidOutput {
    CuvidDeviceJob device;
    AVFrame *frame, *view;
    CuvidParsedFrame picture;
    CUdeviceptr mapped;
    unsigned pitch;
} CuvidOutput;

bool ff_vive_cuvid_drain(uint64_t handle, uint64_t *status)
{
    CuvidOutput *o = (CuvidOutput *)(uintptr_t)handle;
    *status = (int64_t)cuvid_decode_packet(o->device.avctx, NULL);
    return true;
}

bool ff_vive_cuvid_full(uint64_t handle, uint64_t *full)
{
    CuvidOutput *o = (CuvidOutput *)(uintptr_t)handle;
    *full = cuvid_is_buffer_full(o->device.avctx);
    return true;
}

bool ff_vive_cuvid_get_packet(uint64_t handle, uint64_t *status)
{
    CuvidOutput *o = (CuvidOutput *)(uintptr_t)handle;
    CuvidContext *ctx = o->device.avctx->priv_data;
    *status = (int64_t)ff_decode_get_packet(o->device.avctx, ctx->pkt);
    return true;
}

bool ff_vive_cuvid_send_received(uint64_t handle, uint64_t *status)
{
    CuvidOutput *o = (CuvidOutput *)(uintptr_t)handle;
    CuvidContext *ctx = o->device.avctx->priv_data;
    *status = (int64_t)cuvid_decode_packet(o->device.avctx, ctx->pkt);
    av_packet_unref(ctx->pkt);
    return true;
}

bool ff_vive_cuvid_get_display(uint64_t handle, uint64_t *ready)
{
    CuvidOutput *o = (CuvidOutput *)(uintptr_t)handle;
    CuvidContext *ctx = o->device.avctx->priv_data;
    *ready = av_fifo_read(ctx->frame_queue, &o->picture, 1) >= 0 ? 1 : (ctx->decoder_flushing ? 2 : 0);
    return true;
}

bool ff_vive_cuvid_map_picture(uint64_t handle, uint64_t *status)
{
    CuvidOutput *o = (CuvidOutput *)(uintptr_t)handle;
    AVCodecContext *avctx = o->device.avctx;
    CuvidContext *ctx = avctx->priv_data;
    CUVIDPROCPARAMS params = {
        .progressive_frame = o->picture.dispinfo.progressive_frame,
        .second_field = o->picture.second_field, .top_field_first = o->picture.dispinfo.top_field_first,
    };
    *status = (int64_t)CHECK_CU(ctx->cvdl->cuvidMapVideoFrame(ctx->cudecoder, o->picture.dispinfo.picture_index,
                                                              &o->mapped, &o->pitch, &params));
    return true;
}

bool ff_vive_cuvid_frame_kind(uint64_t handle, uint64_t *kind, uint64_t *planes, uint64_t *height, uint64_t *sh, uint64_t *pitch)
{
    CuvidOutput *o = (CuvidOutput *)(uintptr_t)handle;
    AVCodecContext *avctx = o->device.avctx;
    const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(avctx->sw_pix_fmt);
    cudaVideoSurfaceFormat unused;
    *kind = avctx->pix_fmt == AV_PIX_FMT_CUDA ? 1 : (cuvid_native_format(avctx->pix_fmt, &unused) ? 2 : 0);
    *planes = *kind ? d->nb_components : 0; *height = avctx->height;
    *sh = *kind ? d->log2_chroma_h : 0; *pitch = o->pitch;
    return true;
}

bool ff_vive_cuvid_device_buffer(uint64_t handle, uint64_t *status)
{
    CuvidOutput *o = (CuvidOutput *)(uintptr_t)handle;
    CuvidContext *ctx = o->device.avctx->priv_data;
    int ret = av_hwframe_get_buffer(ctx->hwframe, o->frame, 0);
    if (ret < 0) av_log(o->device.avctx, AV_LOG_ERROR, "av_hwframe_get_buffer failed\n");
    *status = (int64_t)ret;
    return true;
}

bool ff_vive_cuvid_frame_props(uint64_t handle, uint64_t *status)
{
    CuvidOutput *o = (CuvidOutput *)(uintptr_t)handle;
    int ret = ff_decode_frame_props(o->device.avctx, o->frame);
    if (ret < 0) av_log(o->device.avctx, AV_LOG_ERROR, "ff_decode_frame_props failed\n");
    *status = (int64_t)ret;
    return true;
}

bool ff_vive_cuvid_software_view(uint64_t handle, uint64_t *status)
{
    CuvidOutput *o = (CuvidOutput *)(uintptr_t)handle;
    CuvidContext *ctx = o->device.avctx->priv_data;
    o->view = av_frame_alloc();
    if (!o->view) {
        av_log(o->device.avctx, AV_LOG_ERROR, "av_frame_alloc failed\n");
        *status = (int64_t)AVERROR(ENOMEM);
    } else {
        o->view->format = AV_PIX_FMT_CUDA; o->view->hw_frames_ctx = av_buffer_ref(ctx->hwframe);
        o->view->width = o->device.avctx->width; o->view->height = o->device.avctx->height;
        *status = o->view->hw_frames_ctx ? 0 : (uint64_t)(int64_t)AVERROR(ENOMEM);
    }
    return true;
}

bool ff_vive_cuvid_destination_pitch(uint64_t handle, uint64_t i, uint64_t *pitch)
{
    CuvidOutput *o = (CuvidOutput *)(uintptr_t)handle;
    *pitch = (uint32_t)o->frame->linesize[i];
    return true;
}

bool ff_vive_cuvid_copy_plane(uint64_t handle, uint64_t i, uint64_t offset, uint64_t width, uint64_t rows, uint64_t *status)
{
    CuvidOutput *o = (CuvidOutput *)(uintptr_t)handle;
    AVCodecContext *avctx = o->device.avctx;
    CuvidContext *ctx = avctx->priv_data;
    AVCUDADeviceContext *hw = ((AVHWDeviceContext *)ctx->hwdevice->data)->hwctx;
    CUDA_MEMCPY2D copy = {
        .srcMemoryType = CU_MEMORYTYPE_DEVICE, .dstMemoryType = CU_MEMORYTYPE_DEVICE,
        .srcDevice = o->mapped, .dstDevice = (CUdeviceptr)o->frame->data[i], .srcPitch = o->pitch,
        .dstPitch = o->frame->linesize[i], .srcY = offset, .WidthInBytes = width, .Height = rows,
    };
    *status = (int64_t)CHECK_CU(ctx->cudl->cuMemcpy2DAsync(&copy, hw->stream));
    return true;
}

bool ff_vive_cuvid_set_plane(uint64_t handle, uint64_t i, uint64_t offset)
{
    CuvidOutput *o = (CuvidOutput *)(uintptr_t)handle;
    o->view->data[i] = (uint8_t *)(uintptr_t)(o->mapped + offset); o->view->linesize[i] = o->pitch;
    return true;
}

bool ff_vive_cuvid_transfer(uint64_t handle, uint64_t *status)
{
    CuvidOutput *o = (CuvidOutput *)(uintptr_t)handle;
    int ret = ff_get_buffer(o->device.avctx, o->frame, 0);
    if (ret < 0) av_log(o->device.avctx, AV_LOG_ERROR, "ff_get_buffer failed\n");
    else {
        ret = av_hwframe_transfer_data(o->frame, o->view, 0);
        if (ret) av_log(o->device.avctx, AV_LOG_ERROR, "av_hwframe_transfer_data failed\n");
    }
    av_frame_free(&o->view);
    *status = (int64_t)ret;
    return true;
}

bool ff_vive_cuvid_properties(uint64_t handle)
{
    CuvidOutput *o = (CuvidOutput *)(uintptr_t)handle;
    AVCodecContext *avctx = o->device.avctx;
    CuvidContext *ctx = avctx->priv_data;
    AVFrame *frame = o->frame;
    CUVIDPARSERDISPINFO *info = &o->picture.dispinfo;
    uint64_t key, flags, pts, previous;
    av_assert0(vive_cuvid_key((uint8_t *)ctx->key_frame, ctx->nb_surfaces * sizeof(*ctx->key_frame),
                              info->picture_index, 0, 1, HAVE_BIGENDIAN, &key));
    av_assert0(vive_cuvid_frame_flags((uint32_t)frame->flags, AV_FRAME_FLAG_KEY, AV_FRAME_FLAG_INTERLACED,
               AV_FRAME_FLAG_TOP_FIELD_FIRST, key, o->picture.is_deinterlacing, info->progressive_frame, info->top_field_first, &flags));
    int64_t time = avctx->pkt_timebase.num && avctx->pkt_timebase.den ?
        av_rescale_q(info->timestamp, (AVRational){1, 10000000}, avctx->pkt_timebase) : info->timestamp;
    av_assert0(vive_cuvid_field_pts(time, ctx->prev_pts, o->picture.second_field, avctx->pkt_timebase.num,
               avctx->pkt_timebase.den, avctx->framerate.num, avctx->framerate.den, &pts, &previous));
    frame->pts = pts; ctx->prev_pts = previous; frame->flags = flags;
    frame->width = avctx->width; frame->height = avctx->height; frame->duration = 0;
    return true;
}

bool ff_vive_cuvid_finish_picture(uint64_t handle, uint64_t failed)
{
    CuvidOutput *o = (CuvidOutput *)(uintptr_t)handle;
    AVCodecContext *avctx = o->device.avctx;
    CuvidContext *ctx = avctx->priv_data;
    av_frame_free(&o->view);
    if (failed) av_frame_unref(o->frame);
    if (o->mapped) CHECK_CU(ctx->cvdl->cuvidUnmapVideoFrame(ctx->cudecoder, o->mapped));
    return true;
}

static int cuvid_output_frame(AVCodecContext *avctx, AVFrame *frame)
{
    CuvidContext *ctx = avctx->priv_data;
    CuvidOutput job = { .device.avctx = avctx, .frame = frame };
    uint64_t status;
    av_log(avctx, AV_LOG_TRACE, "cuvid_output_frame\n");
    av_assert0(vive_cuvid_receive((uintptr_t)&job, ctx->decoder_flushing, (int64_t)AVERROR_EOF,
               (int64_t)AVERROR(EAGAIN), (int64_t)AVERROR_EXTERNAL, (int64_t)AVERROR_BUG, &status));
    return (int)(int64_t)status;
}
