/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg libavcodec/rkmppdec.c, Copyright (c) 2017 Lionel CHAZALLON.
 */
static uint32_t rkmpp_get_frameformat(MppFrameFormat format)
{
    uint64_t drm;
#ifdef DRM_FORMAT_NV12_10
    const uint32_t ten = DRM_FORMAT_NV12_10;
#else
    const uint32_t ten = 0;
#endif
    av_assert0(vive_rkd_drm_format(format, MPP_FMT_YUV420SP, MPP_FMT_YUV420SP_10BIT, DRM_FORMAT_NV12, ten, &drm));
    return drm;
}

bool ff_vive_rkd_pull(uint64_t handle, uint64_t *r, uint64_t *have)
{
    RK_JOB;
    *r = (int64_t)j->decoder->mpi->decode_get_frame(j->decoder->ctx, &j->picture);
    *have = !!j->picture;
    return true;
}
bool ff_vive_rkd_events(uint64_t handle, uint64_t *change, uint64_t *end, uint64_t *discard, uint64_t *error)
{
    RK_JOB;
    *change = mpp_frame_get_info_change(j->picture); *end = mpp_frame_get_eos(j->picture);
    *discard = mpp_frame_get_discard(j->picture); *error = mpp_frame_get_errinfo(j->picture);
    return true;
}
RK_ACTION(drop, if (j->picture) mpp_frame_deinit(&j->picture))
bool ff_vive_rkd_changed(uint64_t handle)
{
    RK_JOB;
    j->avctx->width = mpp_frame_get_width(j->picture);
    j->avctx->height = mpp_frame_get_height(j->picture);
    av_log(j->avctx, AV_LOG_INFO, "Decoder noticed an info change (%dx%d), format=%d\n",
           j->avctx->width, j->avctx->height, (int)mpp_frame_get_fmt(j->picture));
    j->decoder->mpi->control(j->decoder->ctx, MPP_DEC_SET_INFO_CHANGE_READY, NULL);
    return true;
}
bool ff_vive_rkd_pool(uint64_t handle, uint64_t *ok)
{
    RK_JOB;
    av_buffer_unref(&j->decoder->frames_ref);
    j->decoder->frames_ref = av_hwframe_ctx_alloc(j->decoder->device_ref);
    *ok = !!j->decoder->frames_ref;
    return true;
}
bool ff_vive_rkd_init_pool(uint64_t handle, uint64_t *r)
{
    RK_JOB;
    AVHWFramesContext *frames = (AVHWFramesContext *)j->decoder->frames_ref->data;
    frames->format = AV_PIX_FMT_DRM_PRIME;
    frames->sw_format = rkmpp_get_frameformat(mpp_frame_get_fmt(j->picture)) == DRM_FORMAT_NV12
                      ? AV_PIX_FMT_NV12 : AV_PIX_FMT_NONE;
    frames->width = j->avctx->width; frames->height = j->avctx->height;
    *r = (int64_t)av_hwframe_ctx_init(j->decoder->frames_ref);
    return true;
}
bool ff_vive_rkd_properties(uint64_t handle, uint64_t *have, uint64_t *mode, uint64_t *pitch, uint64_t *rows)
{
    RK_JOB; AVFrame *f = j->out;
    f->format = AV_PIX_FMT_DRM_PRIME;
    f->width = mpp_frame_get_width(j->picture); f->height = mpp_frame_get_height(j->picture);
    f->pts = mpp_frame_get_pts(j->picture);
    f->color_range = mpp_frame_get_color_range(j->picture); f->color_primaries = mpp_frame_get_color_primaries(j->picture);
    f->color_trc = mpp_frame_get_color_trc(j->picture); f->colorspace = mpp_frame_get_colorspace(j->picture);
    *mode = mpp_frame_get_mode(j->picture); *have = !!mpp_frame_get_buffer(j->picture);
    *pitch = mpp_frame_get_hor_stride(j->picture); *rows = mpp_frame_get_ver_stride(j->picture);
    return true;
}
bool ff_vive_rkd_fields(uint64_t handle, uint64_t interlaced, uint64_t top)
{
    RK_JOB;
    j->out->flags |= (interlaced ? AV_FRAME_FLAG_INTERLACED : 0) | (top ? AV_FRAME_FLAG_TOP_FIELD_FIRST : 0);
    return true;
}
static void rkmpp_release_frame(void *opaque, uint8_t *data)
{
    RKMPPFrameContext *fc = opaque;
    mpp_frame_deinit(&fc->frame);
    av_refstruct_unref(&fc->decoder_ref);
    av_free(data);
}
bool ff_vive_rkd_publish(uint64_t handle, uint64_t pitch, uint64_t uv_offset, uint64_t *r)
{
    RK_JOB; AVFrame *f = j->out; MppBuffer buffer = mpp_frame_get_buffer(j->picture);
    struct { AVDRMFrameDescriptor desc; RKMPPFrameContext fc; } *owner = av_mallocz(sizeof(*owner));
    *r = (int64_t)AVERROR(ENOMEM);
    if (!owner) return true;
    AVDRMFrameDescriptor *d = &owner->desc;
    d->nb_objects = 1; d->objects[0].fd = mpp_buffer_get_fd(buffer); d->objects[0].size = mpp_buffer_get_size(buffer);
    AVDRMLayerDescriptor *layer = &d->layers[0]; d->nb_layers = 1;
    layer->format = rkmpp_get_frameformat(mpp_frame_get_fmt(j->picture)); layer->nb_planes = 2;
    layer->planes[0].pitch = pitch; layer->planes[1].pitch = pitch; layer->planes[1].offset = uv_offset;
    owner->fc.frame = j->picture;
    f->data[0] = (uint8_t *)d;
    f->buf[0] = av_buffer_create(f->data[0], sizeof(*d), rkmpp_release_frame, &owner->fc, AV_BUFFER_FLAG_READONLY);
    if (!f->buf[0]) { av_free(owner); return true; }
    j->picture = NULL;
    owner->fc.decoder_ref = av_refstruct_ref(j->decoder);
    f->hw_frames_ctx = av_buffer_ref(j->decoder->frames_ref);
    if (f->hw_frames_ctx) *r = 0;
    else av_frame_unref(f);
    return true;
}

bool ff_vive_rkd_retrieve(uint64_t handle, uint64_t *r)
{
    return vive_rkd_picture(handle, MPP_ERR_TIMEOUT, AVERROR(EAGAIN), AVERROR_EOF, AVERROR_UNKNOWN, AVERROR(ENOMEM),
                            MPP_FRAME_FLAG_FIELD_ORDER_MASK, MPP_FRAME_FLAG_DEINTERLACED, MPP_FRAME_FLAG_TOP_FIRST, r);
}
