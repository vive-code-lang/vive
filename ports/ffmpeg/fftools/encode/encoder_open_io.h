/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native FFmpeg object and library operations for the checked filter graph. */

bool venc_clear_target(uint64_t target)
{
    *(Encoder **)(uintptr_t)target = NULL;
    return true;
}

bool venc_allocate_encoder(uint64_t codec, uint64_t sch, uint64_t index, uint64_t parent, uint64_t *enc)
{
    const AVCodec *c = (AVCodec *)(uintptr_t)codec;
    EncoderPriv *p = av_mallocz(sizeof(*p));
    if (p) {
        p->e.class = &enc_class;
        p->log_parent = (void *)(uintptr_t)parent;
        p->sch = (Scheduler *)(uintptr_t)sch;
        p->sch_idx = index;
        snprintf(p->log_name, sizeof(p->log_name), "enc:%s", c->name);
    }
    *enc = (uintptr_t)p;
    return true;
}

bool venc_allocate_context(uint64_t enc, uint64_t codec, uint64_t *ok)
{
    *ok = !!(((Encoder *)(uintptr_t)enc)->enc_ctx = avcodec_alloc_context3((AVCodec *)(uintptr_t)codec));
    return true;
}

bool venc_expose(uint64_t target, uint64_t enc)
{
    *(Encoder **)(uintptr_t)target = (Encoder *)(uintptr_t)enc;
    return true;
}

bool venc_dispose(uint64_t enc)
{
    Encoder *e = (Encoder *)(uintptr_t)enc;
    enc_free(&e);
    return true;
}

bool venc_get_context(uint64_t enc, uint64_t *ctx)
{
    *ctx = (uintptr_t)((Encoder *)(uintptr_t)enc)->enc_ctx;
    return true;
}

bool venc_free_stats(uint64_t ctx)
{
    av_freep(&((AVCodecContext *)(uintptr_t)ctx)->stats_in);
    return true;
}

bool venc_release_context(uint64_t enc)
{
    avcodec_free_context(&((Encoder *)(uintptr_t)enc)->enc_ctx);
    return true;
}

bool venc_release_encoder(uint64_t target)
{
    av_freep((Encoder **)(uintptr_t)target);
    return true;
}

bool venc_hw_formats(uint64_t ctx, uint64_t frames, uint64_t *pixel, uint64_t *hardware)
{
    AVBufferRef *f = (AVBufferRef *)(uintptr_t)frames;
    *pixel = ((AVCodecContext *)(uintptr_t)ctx)->pix_fmt;
    *hardware = f ? ((AVHWFramesContext *)f->data)->format : AV_PIX_FMT_NONE;
    return true;
}

bool venc_hw_config(uint64_t ctx, uint64_t i, uint64_t *config, uint64_t *methods, uint64_t *pixel)
{
    const AVCodecHWConfig *c = avcodec_get_hw_config(((AVCodecContext *)(uintptr_t)ctx)->codec, i);
    *config = (uintptr_t)c;
    *methods = c ? (!!(c->methods & AV_CODEC_HW_CONFIG_METHOD_HW_FRAMES_CTX) |
                     (!!(c->methods & AV_CODEC_HW_CONFIG_METHOD_HW_DEVICE_CTX) << 1)) : 0;
    *pixel = c ? c->pix_fmt : AV_PIX_FMT_NONE;
    return true;
}

bool venc_use_frames(uint64_t enc, uint64_t ctx, uint64_t frames, uint64_t *ok)
{
    AVCodecContext *c = (AVCodecContext *)(uintptr_t)ctx;
    av_log((void *)(uintptr_t)enc, AV_LOG_VERBOSE, "Using input frames context (format %s) with %s encoder.\n",
           av_get_pix_fmt_name(c->pix_fmt), c->codec->name);
    *ok = !!(c->hw_frames_ctx = av_buffer_ref((AVBufferRef *)(uintptr_t)frames));
    return true;
}

bool venc_find_device(uint64_t config, uint64_t *device)
{
    *device = (uintptr_t)hw_device_get_by_type(((AVCodecHWConfig *)(uintptr_t)config)->device_type);
    return true;
}

bool venc_use_device(uint64_t enc, uint64_t ctx, uint64_t device, uint64_t *ok)
{
    AVCodecContext *c = (AVCodecContext *)(uintptr_t)ctx;
    HWDevice *d = (HWDevice *)(uintptr_t)device;
    av_log((void *)(uintptr_t)enc, AV_LOG_VERBOSE, "Using device %s (type %s) with %s encoder.\n",
           d->name, av_hwdevice_get_type_name(d->type), c->codec->name);
    *ok = !!(c->hw_device_ctx = av_buffer_ref(d->device_ref));
    return true;
}

bool venc_open_media(uint64_t ost, uint64_t frame, uint64_t *stream, uint64_t *codec)
{
    OutputStream *s = (OutputStream *)(uintptr_t)ost;
    AVCodecContext *ctx = s->enc->enc_ctx;
    av_assert0(frame || (ctx->codec->type != AVMEDIA_TYPE_VIDEO && ctx->codec->type != AVMEDIA_TYPE_AUDIO));
    *stream = s->type;
    *codec = ctx->codec_type;
    return true;
}

bool venc_clone_sides(uint64_t ost, uint64_t frame, uint64_t *code)
{
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    AVCodecContext *c = ((OutputStream *)(uintptr_t)ost)->enc->enc_ctx;
    FrameData *fd;
    av_assert0(f->opaque_ref);
    fd = (FrameData *)f->opaque_ref->data;
    *code = clone_side_data(&c->decoded_side_data, &c->nb_decoded_side_data, fd->side_data, fd->nb_side_data,
                            AV_FRAME_SIDE_DATA_FLAG_UNIQUE);
    return true;
}

bool venc_clock_fields(uint64_t ost, uint64_t frame)
{
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    AVCodecContext *c = ((OutputStream *)(uintptr_t)ost)->enc->enc_ctx;
    c->time_base = f->time_base;
    c->framerate = ((FrameData *)f->opaque_ref->data)->frame_rate_filter;
    return true;
}

bool venc_audio_fields(uint64_t ost, uint64_t frame, uint64_t *code)
{
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    AVCodecContext *c = ((OutputStream *)(uintptr_t)ost)->enc->enc_ctx;
    av_assert0(f->format != AV_SAMPLE_FMT_NONE && f->sample_rate > 0 && f->ch_layout.nb_channels > 0);
    c->sample_fmt = f->format;
    c->sample_rate = f->sample_rate;
    *code = av_channel_layout_copy(&c->ch_layout, &f->ch_layout);
    return true;
}

bool venc_video_fields(uint64_t ost, uint64_t frame)
{
    OutputStream *s = (OutputStream *)(uintptr_t)ost;
    AVCodecContext *c = s->enc->enc_ctx;
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    av_assert0(f->format != AV_PIX_FMT_NONE && f->width > 0 && f->height > 0);
    c->width = f->width; c->height = f->height;
    c->sample_aspect_ratio = s->frame_aspect_ratio.num ? av_mul_q(s->frame_aspect_ratio, (AVRational){ c->height, c->width }) :
                                                        f->sample_aspect_ratio;
    c->pix_fmt = f->format;
    return true;
}

bool venc_depth(uint64_t ost, uint64_t frame, uint64_t audio, uint64_t *specified, uint64_t *decoded, uint64_t *maximum)
{
    OutputStream *s = (OutputStream *)(uintptr_t)ost;
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    AVCodecContext *c = s->enc->enc_ctx;
    *specified = s->bits_per_raw_sample;
    *decoded = ((FrameData *)f->opaque_ref->data)->bits_per_raw_sample;
    *maximum = *specified ? 0 : audio ? (av_get_bytes_per_sample(c->sample_fmt) << 3) :
                                       av_pix_fmt_desc_get(c->pix_fmt)->comp[0].depth;
    return true;
}

bool venc_store_depth(uint64_t ost, uint64_t value)
{
    ((OutputStream *)(uintptr_t)ost)->enc->enc_ctx->bits_per_raw_sample = (int)value;
    return true;
}

bool venc_copy_colors(uint64_t ost, uint64_t frame)
{
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    AVCodecContext *c = ((OutputStream *)(uintptr_t)ost)->enc->enc_ctx;
    c->color_range = f->color_range;
    c->color_primaries = f->color_primaries;
    c->color_trc = f->color_trc;
    c->colorspace = f->colorspace;
    c->alpha_mode = f->alpha_mode;
    return true;
}

bool venc_chroma(uint64_t ost, uint64_t frame, uint64_t *current, uint64_t *incoming, uint64_t *unspecified)
{
    *current = ((OutputStream *)(uintptr_t)ost)->enc->enc_ctx->chroma_sample_location;
    *incoming = ((AVFrame *)(uintptr_t)frame)->chroma_location;
    *unspecified = AVCHROMA_LOC_UNSPECIFIED;
    return true;
}

bool venc_set_chroma(uint64_t ost, uint64_t value)
{
    ((OutputStream *)(uintptr_t)ost)->enc->enc_ctx->chroma_sample_location = value;
    return true;
}

bool venc_chroma_warning(uint64_t ost, uint64_t frame)
{
    Encoder *e = ((OutputStream *)(uintptr_t)ost)->enc;
    av_log(e, AV_LOG_WARNING, "Requested chroma sample location '%s' does not match the frame tagged sample location '%s'; result may be incorrect.\n",
           av_chroma_location_name(e->enc_ctx->chroma_sample_location), av_chroma_location_name(((AVFrame *)(uintptr_t)frame)->chroma_location));
    return true;
}

bool venc_field_flags(uint64_t ost, uint64_t frame, uint64_t *codec_interlaced, uint64_t *frame_interlaced, uint64_t *user_top, uint64_t *frame_top, uint64_t *mjpeg)
{
    OutputStream *s = (OutputStream *)(uintptr_t)ost;
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    AVCodecContext *c = s->enc->enc_ctx;
    *codec_interlaced = !!(c->flags & (AV_CODEC_FLAG_INTERLACED_DCT | AV_CODEC_FLAG_INTERLACED_ME));
    *frame_interlaced = !!(f->flags & AV_FRAME_FLAG_INTERLACED);
    #if FFMPEG_OPT_TOP
    *user_top = s->top_field_first;
    #else
    *user_top = -1;
    #endif
    *frame_top = !!(f->flags & AV_FRAME_FLAG_TOP_FIELD_FIRST);
    *mjpeg = c->codec->id == AV_CODEC_ID_MJPEG;
    return true;
}

bool venc_field_order(uint64_t ost, uint64_t mode)
{
    static const enum AVFieldOrder orders[] = { AV_FIELD_PROGRESSIVE, AV_FIELD_TT, AV_FIELD_BB, AV_FIELD_TB, AV_FIELD_BT };
    ((OutputStream *)(uintptr_t)ost)->enc->enc_ctx->field_order = orders[mode];
    return true;
}

bool venc_subtitle_dimensions(uint64_t ost)
{
    OutputStream *s = (OutputStream *)(uintptr_t)ost;
    AVCodecContext *c = s->enc->enc_ctx;
    c->time_base = AV_TIME_BASE_Q;
    if (!c->width) {
        c->width = s->ist->par->width;
        c->height = s->ist->par->height;
    }
    return true;
}

bool venc_subtitle_header(uint64_t ost, uint64_t *exists)
{
    OutputStream *s = (OutputStream *)(uintptr_t)ost;
    Decoder *d = s->ist ? s->ist->decoder : NULL;
    av_assert0(d);
    *exists = !!d->subtitle_header;
    return true;
}

bool venc_copy_header(uint64_t ost, uint64_t *ok)
{
    OutputStream *s = (OutputStream *)(uintptr_t)ost;
    AVCodecContext *c = s->enc->enc_ctx;
    Decoder *d = s->ist->decoder;
    c->subtitle_header = av_mallocz(d->subtitle_header_size + 1);
    if (c->subtitle_header) {
        memcpy(c->subtitle_header, d->subtitle_header, d->subtitle_header_size);
        c->subtitle_header_size = d->subtitle_header_size;
    }
    *ok = !!c->subtitle_header;
    return true;
}

bool venc_invalid_media(void)
{
    av_assert0(0);
    return true;
}

bool venc_encoder_flags(uint64_t ost, uint64_t *exact, uint64_t *reorder)
{
    OutputStream *s = (OutputStream *)(uintptr_t)ost;
    *exact = s->bitexact;
    *reorder = !!(s->enc->enc_ctx->codec->capabilities & AV_CODEC_CAP_ENCODER_REORDERED_OPAQUE);
    return true;
}

bool venc_apply_flags(uint64_t ost, uint64_t exact, uint64_t reorder)
{
    AVCodecContext *c = ((OutputStream *)(uintptr_t)ost)->enc->enc_ctx;
    if (exact) c->flags |= AV_CODEC_FLAG_BITEXACT;
    if (reorder) c->flags |= AV_CODEC_FLAG_COPY_OPAQUE;
    c->flags |= AV_CODEC_FLAG_FRAME_DURATION;
    return true;
}

bool venc_open_hw(uint64_t ost, uint64_t frame, uint64_t *code)
{
    Encoder *e = ((OutputStream *)(uintptr_t)ost)->enc;
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    *code = hw_device_setup_for_encode(e, e->enc_ctx, f ? f->hw_frames_ctx : NULL);
    return true;
}

bool venc_open_codec(uint64_t ost, uint64_t *code)
{
    AVCodecContext *c = ((OutputStream *)(uintptr_t)ost)->enc->enc_ctx;
    *code = avcodec_open2(c, c->codec, NULL);
    return true;
}

bool venc_open_error(uint64_t ost, uint64_t hardware, uint64_t code)
{
    Encoder *e = ((OutputStream *)(uintptr_t)ost)->enc;
    if (hardware)
        av_log(e, AV_LOG_ERROR, "Encoding hardware device setup failed: %s\n", av_err2str((int)code));
    else
        av_log(e, AV_LOG_ERROR, "Error while opening encoder - maybe incorrect parameters such as bit_rate, rate, width or height.\n");
    return true;
}

bool venc_mark_open(uint64_t ost, uint64_t *samples, uint64_t *rate, uint64_t *exempt)
{
    EncoderPriv *p = ep_from_enc(((OutputStream *)(uintptr_t)ost)->enc);
    p->opened = 1;
    *samples = p->e.enc_ctx->frame_size;
    *rate = p->e.enc_ctx->bit_rate;
    *exempt = p->e.enc_ctx->codec_id == AV_CODEC_ID_CODEC2;
    return true;
}

bool venc_warn_bitrate(uint64_t ost)
{
    av_log(((OutputStream *)(uintptr_t)ost)->enc, AV_LOG_WARNING, "The bitrate parameter is set too low. It takes bits/s as argument, not kbits/s\n");
    return true;
}

bool venc_init_output(uint64_t ost, uint64_t *code)
{
    OutputStream *s = (OutputStream *)(uintptr_t)ost;
    *code = of_stream_init(s->file, s, s->enc->enc_ctx);
    return true;
}
