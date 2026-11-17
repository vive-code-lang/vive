/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_vtf_frame_info(uint64_t frame, uint64_t *format, uint64_t *width, uint64_t *height)
{
    const AVFrame *f = VTF_AS(AVFrame, frame);
    *format = f->format;
    *width = f->width;
    *height = f->height;
    return true;
}

bool ff_vive_vtf_context_info(uint64_t frames, uint64_t *format, uint64_t *width, uint64_t *height)
{
    AVHWFramesContext *c = VTF_AS(AVHWFramesContext, frames);
    *format = c->sw_format;
    *width = c->width;
    *height = c->height;
    return true;
}

bool ff_vive_vtf_buffer(uint64_t frame, uint64_t *pixel)
{
    *pixel = (uintptr_t)VTF_AS(AVFrame, frame)->data[3];
    return true;
}

bool ff_vive_vtf_pixel_info(uint64_t pixel, uint64_t *format, uint64_t *width, uint64_t *height)
{
    CVPixelBufferRef p = (CVPixelBufferRef)(uintptr_t)pixel;
    *format = av_map_videotoolbox_format_to_pixfmt(CVPixelBufferGetPixelFormatType(p));
    *width = CVPixelBufferGetWidth(p);
    *height = CVPixelBufferGetHeight(p);
    return true;
}

bool ff_vive_vtf_set_format(uint64_t frame, uint64_t format)
{
    VTF_AS(AVFrame, frame)->format = format;
    return true;
}

bool ff_vive_vtf_set_size(uint64_t frame, uint64_t width, uint64_t height)
{
    AVFrame *f = VTF_AS(AVFrame, frame);
    f->width = width;
    f->height = height;
    return true;
}

bool ff_vive_vtf_lock(uint64_t pixel, uint64_t flags, uint64_t *status)
{
    *status = CVPixelBufferLockBaseAddress((CVPixelBufferRef)(uintptr_t)pixel, flags);
    return true;
}

bool ff_vive_vtf_unlock(uint64_t pixel, uint64_t flags)
{
    CVPixelBufferUnlockBaseAddress((CVPixelBufferRef)(uintptr_t)pixel, flags);
    return true;
}

bool ff_vive_vtf_planes(uint64_t pixel, uint64_t *planar, uint64_t *count)
{
    CVPixelBufferRef p = (CVPixelBufferRef)(uintptr_t)pixel;
    *planar = CVPixelBufferIsPlanar(p);
    *count = *planar ? CVPixelBufferGetPlaneCount(p) : 0;
    return true;
}

bool ff_vive_vtf_address(uint64_t frame, uint64_t pixel, uint64_t plane, uint64_t planar)
{
    AVFrame *f = VTF_AS(AVFrame, frame);
    CVPixelBufferRef p = (CVPixelBufferRef)(uintptr_t)pixel;
    f->data[plane] = planar ? CVPixelBufferGetBaseAddressOfPlane(p, plane) : CVPixelBufferGetBaseAddress(p);
    f->linesize[plane] = planar ? CVPixelBufferGetBytesPerRowOfPlane(p, plane) : CVPixelBufferGetBytesPerRow(p);
    return true;
}

bool ff_vive_vtf_hold_map(uint64_t src, uint64_t dst, uint64_t flags, uint64_t *status)
{
    AVFrame *f = VTF_AS(AVFrame, src);
    *status = ff_hwframe_map_create(f->hw_frames_ctx, VTF_AS(AVFrame, dst), f, vt_unmap, (void *)(uintptr_t)flags);
    return true;
}

bool ff_vive_vtf_report_map(uint64_t frames, uint64_t pixel, uint64_t kind)
{
    void *ctx = VTF_AS(void, frames);
    if (!kind) {
        OSType cv = CVPixelBufferGetPixelFormatType((CVPixelBufferRef)(uintptr_t)pixel);
        av_log(ctx, AV_LOG_ERROR, "Unsupported or mismatching pixel format: %s\n", av_fourcc2str(cv));
    } else if (kind == 1) av_log(ctx, AV_LOG_ERROR, "Inconsistent frame dimensions.\n");
    else av_log(ctx, AV_LOG_ERROR, "Error locking the pixel buffer.\n");
    return true;
}

bool ff_vive_vtf_new_frame(uint64_t *frame)
{
    *frame = (uintptr_t)av_frame_alloc();
    return true;
}

bool ff_vive_vtf_free_frame(uint64_t frame)
{
    AVFrame *f = VTF_AS(AVFrame, frame);
    av_frame_free(&f);
    return true;
}

bool ff_vive_vtf_copy_frame(uint64_t to, uint64_t source, uint64_t *status)
{
    *status = av_frame_copy(VTF_AS(AVFrame, to), VTF_AS(AVFrame, source));
    return true;
}

bool ff_vive_vtf_copy_props(uint64_t to, uint64_t source, uint64_t *status)
{
    *status = av_frame_copy_props(VTF_AS(AVFrame, to), VTF_AS(AVFrame, source));
    return true;
}

bool ff_vive_vtf_attach(uint64_t frames, uint64_t gpu, uint64_t plain, uint64_t *status)
{
    *status = vt_pixbuf_set_attachments(VTF_AS(void, frames),
             (CVPixelBufferRef)VTF_AS(AVFrame, gpu)->data[3], VTF_AS(AVFrame, plain));
    return true;
}

static int vt_transfer_data_from(AVHWFramesContext *ctx, AVFrame *dst, const AVFrame *src)
{
    uint64_t rc;
    return vive_vt_transfer((uintptr_t)ctx, (uintptr_t)src, (uintptr_t)dst, 0, AV_HWFRAME_MAP_READ,
                            AV_HWFRAME_MAP_READ, kCVPixelBufferLock_ReadOnly, AVERROR(EINVAL),
                            AVERROR(ENOMEM), AVERROR_UNKNOWN, &rc) ? (int)rc : AVERROR_BUG;
}

static int vt_transfer_data_to(AVHWFramesContext *ctx, AVFrame *dst, const AVFrame *src)
{
    uint64_t rc;
    return vive_vt_transfer((uintptr_t)ctx, (uintptr_t)dst, (uintptr_t)src, 1,
                            AV_HWFRAME_MAP_WRITE | AV_HWFRAME_MAP_OVERWRITE, AV_HWFRAME_MAP_READ,
                            kCVPixelBufferLock_ReadOnly, AVERROR(EINVAL), AVERROR(ENOMEM), AVERROR_UNKNOWN,
                            &rc) ? (int)rc : AVERROR_BUG;
}

static int vt_map_from(AVHWFramesContext *ctx, AVFrame *dst, const AVFrame *src, int flags)
{
    uint64_t rc;
    return vive_vt_map_from((uintptr_t)ctx, (uintptr_t)dst, (uintptr_t)src, flags, AV_PIX_FMT_NONE,
                            AV_HWFRAME_MAP_READ, kCVPixelBufferLock_ReadOnly, AVERROR(ENOSYS),
                            AVERROR_UNKNOWN, &rc) ? (int)rc : AVERROR_BUG;
}
