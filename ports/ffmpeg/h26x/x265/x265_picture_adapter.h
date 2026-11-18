/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg libx265 picture bindings, Copyright 2013–2014 Derek Buitenhuis.
 */
static const AVFrameSideData *vx265_roi(const FFViveX265Frame *f)
{
    return av_frame_get_side_data(f->frame, AV_FRAME_DATA_REGIONS_OF_INTEREST);
}

bool ff_vive_x265_roi_settings(uint64_t job, uint64_t *present, uint64_t *aq,
                               uint64_t *warned, uint64_t *qg)
{
    FFViveX265Frame *f = vx265_frame(job);
    *present = vx265_roi(f) != NULL;
    *aq = f->ctx->params->rc.aqMode != X265_AQ_NONE;
    *warned = f->ctx->roi_warned;
    *qg = f->ctx->params->rc.qgSize;
    return true;
}

bool ff_vive_x265_warn_roi(uint64_t job)
{
    libx265Context *ctx = vx265_frame(job)->ctx;
    ctx->roi_warned = 1;
    av_log(ctx, AV_LOG_WARNING, "Adaptive quantization must be enabled to use ROI encoding, skipping ROI.\n");
    return true;
}

bool ff_vive_x265_roi_info(uint64_t job, uint64_t *bytes, uint64_t *width,
                           uint64_t *height, uint64_t *depth)
{
    FFViveX265Frame *f = vx265_frame(job);
    *bytes = vx265_roi(f)->size;
    *width = f->frame->width;
    *height = f->frame->height;
    *depth = f->input.bitDepth;
    return true;
}

bool ff_vive_x265_roi_layout(uint64_t job, uint64_t *stride, uint64_t *fields, uint64_t *available)
{
    const AVFrameSideData *sd = vx265_roi(vx265_frame(job));
    uint32_t self_size = 0;
    *available = sd->buf ? sd->buf->size - (sd->data - sd->buf->data) : sd->size;
    if (*available >= sizeof(self_size))
        memcpy(&self_size, sd->data, sizeof(self_size));
    *stride = self_size;
    *fields = sizeof(AVRegionOfInterest);
    return true;
}

bool ff_vive_x265_roi_allocate(uint64_t job, uint64_t count, uint64_t *ok)
{
    x265_picture *pic = &vx265_frame(job)->input;
    pic->quantOffsets = av_calloc(count, sizeof(*pic->quantOffsets));
    *ok = pic->quantOffsets != NULL;
    return true;
}

bool ff_vive_x265_roi_values(uint64_t job, uint64_t at, uint64_t *left, uint64_t *top,
                             uint64_t *right, uint64_t *bottom, uint64_t *num, uint64_t *den)
{
    AVRegionOfInterest roi;
    memcpy(&roi, vx265_roi(vx265_frame(job))->data + at, sizeof(roi));
    *left = (int64_t)roi.left;
    *top = (int64_t)roi.top;
    *right = (int64_t)roi.right;
    *bottom = (int64_t)roi.bottom;
    *num = (int64_t)roi.qoffset.num;
    *den = (int64_t)roi.qoffset.den;
    return true;
}

bool ff_vive_x265_roi_paint(uint64_t job, uint64_t cols, uint64_t rows, uint64_t block,
                            uint64_t left, uint64_t top, uint64_t right, uint64_t bottom,
                            uint64_t num, uint64_t den, uint64_t qp)
{
    float *offsets = vx265_frame(job)->input.quantOffsets;
    return vive_x265_roi_rectangle((uint8_t *)offsets, cols * rows * sizeof(*offsets),
                                   cols, rows, block, left, top, right, bottom, num, den, qp,
                                   HAVE_BIGENDIAN);
}

bool ff_vive_x265_free_offsets(uint64_t job)
{
    av_freep(&vx265_frame(job)->input.quantOffsets);
    return true;
}

bool ff_vive_x265_note(uint64_t job, uint64_t kind)
{
    FFViveX265Frame *f = vx265_frame(job);
    switch (kind) {
    case 0: av_log(f->ctx, AV_LOG_ERROR, "Invalid AVRegionOfInterest.self_size.\n"); break;
    case 1: av_log(f->ctx, AV_LOG_ERROR, "AVRegionOfInterest.qoffset.den must not be zero.\n"); break;
    case 2: av_log(f->av, AV_LOG_ERROR, "Not enough memory for closed captions, skipping\n"); break;
    case 3: av_log(f->av, AV_LOG_ERROR, "Dolby Vision enabled, but received frame without AV_FRAME_DATA_DOVI_METADATA"); break;
    }
    return true;
}

bool ff_vive_x265_input_state(uint64_t job, uint64_t *ctx, uint64_t *components,
                              uint64_t *forced, uint64_t *type, uint64_t *copy,
                              uint64_t *cc, uint64_t *udu, uint64_t *dovi)
{
    FFViveX265Frame *f = vx265_frame(job);
    *ctx = (uintptr_t)f->ctx;
    *components = av_pix_fmt_desc_get(f->av->pix_fmt)->nb_components;
    *forced = f->ctx->forced_idr;
    *type = f->frame->pict_type;
    *copy = !!(f->av->flags & AV_CODEC_FLAG_COPY_OPAQUE);
    *cc = f->ctx->a53_cc;
    *udu = f->ctx->udu_sei;
#if X265_BUILD >= 167
    *dovi = f->ctx->dovi.cfg.dv_profile;
#else
    *dovi = 0;
#endif
    return true;
}

bool ff_vive_x265_input_plane(uint64_t job, uint64_t i)
{
    FFViveX265Frame *f = vx265_frame(job);
    f->input.planes[i] = f->frame->data[i];
    f->input.stride[i] = f->frame->linesize[i];
    return true;
}

bool ff_vive_x265_input_timing(uint64_t job, uint64_t type)
{
    FFViveX265Frame *f = vx265_frame(job);
    f->input.pts = f->frame->pts;
    f->input.bitDepth = av_pix_fmt_desc_get(f->av->pix_fmt)->comp[0].depth;
    f->input.sliceType = type;
    return true;
}

bool ff_vive_x265_save_duration(uint64_t job, uint64_t slot)
{
    FFViveX265Frame *f = vx265_frame(job);
    f->ctx->rd[slot].duration = f->frame->duration;
    return true;
}

bool ff_vive_x265_save_opaque(uint64_t job, uint64_t slot, uint64_t *status)
{
    FFViveX265Frame *f = vx265_frame(job);
    ReorderedData *rd = &f->ctx->rd[slot];
    rd->frame_opaque = f->frame->opaque;
    *status = (int64_t)av_buffer_replace(&rd->frame_opaque_ref, f->frame->opaque_ref);
    return true;
}

bool ff_vive_x265_input_user(uint64_t job, uint64_t tag)
{
    vx265_frame(job)->input.userData = (void *)(uintptr_t)tag;
    return true;
}

bool ff_vive_x265_caption(uint64_t job, uint64_t *status, uint64_t *data, uint64_t *bytes)
{
    void *payload = NULL;
    size_t len = 0;
    *status = (int64_t)ff_alloc_a53_sei(vx265_frame(job)->frame, 0, &payload, &len);
    *data = (uintptr_t)payload;
    *bytes = len;
    return true;
}

bool ff_vive_x265_reserve_payload(uint64_t job, uint64_t count, uint64_t *ok)
{
    FFViveX265Frame *f = vx265_frame(job);
    void *storage = av_fast_realloc(f->ctx->sei_data, &f->ctx->sei_data_size,
                                    count * sizeof(x265_sei_payload));
    *ok = storage != NULL;
    if (storage) {
        f->ctx->sei_data = storage;
        f->input.userSEI.payloads = storage;
    }
    return true;
}

bool ff_vive_x265_side_count(uint64_t job, uint64_t *count)
{
    *count = vx265_frame(job)->frame->nb_side_data;
    return true;
}

bool ff_vive_x265_user_data(uint64_t job, uint64_t index, uint64_t *matches,
                            uint64_t *data, uint64_t *bytes)
{
    const AVFrameSideData *sd = vx265_frame(job)->frame->side_data[index];
    *matches = sd->type == AV_FRAME_DATA_SEI_UNREGISTERED;
    *data = (uintptr_t)sd->data;
    *bytes = sd->size;
    return true;
}

bool ff_vive_x265_duplicate(uint64_t data, uint64_t bytes, uint64_t *copy)
{
    *copy = (uintptr_t)av_memdup((const void *)(uintptr_t)data, bytes);
    return true;
}

bool ff_vive_x265_free(uint64_t data)
{
    av_free((void *)(uintptr_t)data);
    return true;
}

bool ff_vive_x265_payload(uint64_t job, uint64_t at, uint64_t data, uint64_t bytes, uint64_t registered)
{
    x265_sei *sei = &vx265_frame(job)->input.userSEI;
    x265_sei_payload *payload = &sei->payloads[at];
    payload->payload = (uint8_t *)(uintptr_t)data;
    payload->payloadSize = bytes;
    payload->payloadType = (SEIPayloadType)(registered ? SEI_TYPE_USER_DATA_REGISTERED_ITU_T_T35 :
                                                         SEI_TYPE_USER_DATA_UNREGISTERED);
    sei->numPayloads = at + 1;
    return true;
}

bool ff_vive_x265_payload_count(uint64_t job, uint64_t *count)
{
    *count = vx265_frame(job)->input.userSEI.numPayloads;
    return true;
}

bool ff_vive_x265_free_payload(uint64_t job, uint64_t index)
{
    av_free(vx265_frame(job)->input.userSEI.payloads[index].payload);
    return true;
}

bool ff_vive_x265_rpu_data(uint64_t job, uint64_t *side)
{
#if X265_BUILD >= 167
    const AVFrameSideData *sd = av_frame_get_side_data(vx265_frame(job)->frame, AV_FRAME_DATA_DOVI_METADATA);
    *side = (uintptr_t)sd;
#else
    *side = 0;
#endif
    return true;
}

bool ff_vive_x265_rpu(uint64_t job, uint64_t side, uint64_t *status)
{
#if X265_BUILD >= 167
    FFViveX265Frame *f = vx265_frame(job);
    const AVFrameSideData *sd = (const AVFrameSideData *)(uintptr_t)side;
    *status = (int64_t)ff_dovi_rpu_generate(&f->ctx->dovi, (const AVDOVIMetadata *)sd->data,
                                           FF_DOVI_WRAP_NAL, &f->input.rpu.payload, &f->input.rpu.payloadSize);
#else
    *status = 0;
#endif
    return true;
}

bool ff_vive_x265_free_rpu(uint64_t job)
{
#if X265_BUILD >= 167
    av_freep(&vx265_frame(job)->input.rpu.payload);
#endif
    return true;
}

bool ff_vive_x265_input_owner(uint64_t job, uint64_t *ctx, uint64_t *tag)
{
    FFViveX265Frame *f = vx265_frame(job);
    *ctx = (uintptr_t)f->ctx;
    *tag = (uintptr_t)f->input.userData;
    return true;
}

bool ff_vive_x265_reset_input(uint64_t job)
{
    x265_picture *pic = &vx265_frame(job)->input;
    pic->userData = NULL;
    pic->userSEI.numPayloads = 0;
    return true;
}
