/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native FFmpeg object and library operations for the checked decoder. */

bool vdec_worker_codec_type(uint64_t dp, uint64_t *type)
{
    *type = ((DecoderPriv *)(uintptr_t)dp)->dec_ctx->codec_type;
    return true;
}

bool vdec_worker_subtitle(uint64_t dp, uint64_t pkt, uint64_t frame, uint64_t *code)
{
    *code = transcode_subtitles((DecoderPriv *)(uintptr_t)dp, (AVPacket *)(uintptr_t)pkt, (AVFrame *)(uintptr_t)frame);
    return true;
}

bool vdec_worker_size(uint64_t pkt, uint64_t *bytes)
{
    *bytes = ((AVPacket *)(uintptr_t)pkt)->size;
    return true;
}

bool vdec_worker_flags(uint64_t dp, uint64_t *value)
{
    *value = ((DecoderPriv *)(uintptr_t)dp)->flags;
    return true;
}

bool vdec_worker_clear_ts(uint64_t pkt)
{
    AVPacket *p = (AVPacket *)(uintptr_t)pkt;
    p->pts = p->dts = AV_NOPTS_VALUE;
    return true;
}

bool vdec_worker_packet_data_handle(uint64_t pkt, uint64_t *fd)
{
    *fd = (uintptr_t)packet_data((AVPacket *)(uintptr_t)pkt);
    return true;
}

bool vdec_worker_stamp_pre(uint64_t fd)
{
    ((FrameData *)(uintptr_t)fd)->wallclock[LATENCY_PROBE_DEC_PRE] = av_gettime_relative();
    return true;
}

bool vdec_worker_submit(uint64_t dp, uint64_t pkt, uint64_t *code)
{
    *code = avcodec_send_packet(((DecoderPriv *)(uintptr_t)dp)->dec_ctx, (AVPacket *)(uintptr_t)pkt);
    return true;
}

bool vdec_worker_fail_fast(uint64_t *yes)
{
    *yes = exit_on_error;
    return true;
}

bool vdec_worker_add_error(uint64_t dp)
{
    ((DecoderPriv *)(uintptr_t)dp)->dec.decode_errors++;
    return true;
}

bool vdec_worker_decoded(uint64_t dp, uint64_t *count)
{
    *count = ((DecoderPriv *)(uintptr_t)dp)->dec.frames_decoded;
    return true;
}

bool vdec_worker_frame_unref(uint64_t frame)
{
    av_frame_unref((AVFrame *)(uintptr_t)frame);
    return true;
}

bool vdec_worker_receive_frame(uint64_t dp, uint64_t frame, uint64_t sync, uint64_t *code)
{
    DecoderPriv *p = (DecoderPriv *)(uintptr_t)dp;
    update_benchmark(NULL);
    *code = avcodec_receive_frame_flags(p->dec_ctx, (AVFrame *)(uintptr_t)frame, sync ? AV_CODEC_RECEIVE_FRAME_FLAG_SYNCHRONOUS : 0);
    update_benchmark("decode_%s %s", av_get_media_type_string(p->dec_ctx->codec_type), p->parent_name);
    return true;
}

bool vdec_worker_require(uint64_t ok)
{
    av_assert0(ok);
    return true;
}

bool vdec_worker_frame_errors(uint64_t frame, uint64_t *errors, uint64_t *corrupt)
{
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    *errors = f->decode_error_flags;
    *corrupt = !!(f->flags & AV_FRAME_FLAG_CORRUPT);
    return true;
}

bool vdec_worker_frame_data_handle(uint64_t frame, uint64_t *fd)
{
    *fd = (uintptr_t)frame_data((AVFrame *)(uintptr_t)frame);
    return true;
}

bool vdec_worker_stamp_output(uint64_t dp, uint64_t frame, uint64_t fd)
{
    AVCodecContext *dec = ((DecoderPriv *)(uintptr_t)dp)->dec_ctx;
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    FrameData *d = (FrameData *)(uintptr_t)fd;
    d->dec.pts = f->pts;
    d->dec.tb = dec->pkt_timebase;
    d->dec.frame_num = dec->frame_num - 1;
    d->bits_per_raw_sample = dec->bits_per_raw_sample;
    d->wallclock[LATENCY_PROBE_DEC_POST] = av_gettime_relative();
    f->time_base = dec->pkt_timebase;
    return true;
}

bool vdec_worker_audio(uint64_t dp, uint64_t frame)
{
    DecoderPriv *p = (DecoderPriv *)(uintptr_t)dp;
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    p->dec.samples_decoded += f->nb_samples;
    audio_ts_process(p, f);
    return true;
}

bool vdec_worker_video(uint64_t dp, uint64_t frame, uint64_t *code, uint64_t *mask)
{
    unsigned outputs = 1;
    *code = video_frame_process((DecoderPriv *)(uintptr_t)dp, (AVFrame *)(uintptr_t)frame, &outputs);
    *mask = outputs;
    return true;
}

bool vdec_worker_count_frame(uint64_t dp)
{
    ((DecoderPriv *)(uintptr_t)dp)->dec.frames_decoded++;
    return true;
}

bool vdec_worker_temp_ref(uint64_t dp, uint64_t frame, uint64_t *code, uint64_t *target)
{
    AVFrame *temp = ((DecoderPriv *)(uintptr_t)dp)->frame_tmp_ref;
    *code = av_frame_ref(temp, (AVFrame *)(uintptr_t)frame);
    *target = (uintptr_t)temp;
    return true;
}

bool vdec_worker_send(uint64_t dp, uint64_t index, uint64_t frame, uint64_t *code)
{
    DecoderPriv *p = (DecoderPriv *)(uintptr_t)dp;
    *code = sch_dec_send(p->sch, p->sch_idx, index, (AVFrame *)(uintptr_t)frame);
    return true;
}

bool vdec_worker_thread_zero(uint64_t thread)
{
    memset((DecThreadContext *)(uintptr_t)thread, 0, sizeof(DecThreadContext));
    return true;
}

bool vdec_worker_thread_frame_new(uint64_t thread, uint64_t *allocated)
{
    *allocated = (uintptr_t)(((DecThreadContext *)(uintptr_t)thread)->frame = av_frame_alloc());
    return true;
}

bool vdec_worker_thread_packet_new(uint64_t thread, uint64_t *allocated)
{
    *allocated = (uintptr_t)(((DecThreadContext *)(uintptr_t)thread)->pkt = av_packet_alloc());
    return true;
}

bool vdec_worker_thread_free(uint64_t thread)
{
    DecThreadContext *t = (DecThreadContext *)(uintptr_t)thread;
    av_packet_free(&t->pkt);
    av_frame_free(&t->frame);
    return true;
}

bool vdec_worker_uninit(uint64_t thread)
{
    dec_thread_uninit((DecThreadContext *)(uintptr_t)thread);
    return true;
}

bool vdec_worker_init(uint64_t thread, uint64_t *code)
{
    *code = dec_thread_init((DecThreadContext *)(uintptr_t)thread);
    return true;
}

bool vdec_worker_identity(uint64_t dp, uint64_t *index, uint64_t *parent, uint64_t *context)
{
    DecoderPriv *p = (DecoderPriv *)(uintptr_t)dp;
    *index = p->index;
    *parent = (uintptr_t)p->parent_name;
    *context = (uintptr_t)p->dec_ctx;
    return true;
}

bool vdec_worker_append_name(uint64_t dp, uint64_t name, uint64_t kind)
{
    DecoderPriv *p = (DecoderPriv *)(uintptr_t)dp;
    char *s = (char *)(uintptr_t)name;
    switch (kind) {
    case 0: av_strlcatf(s, 16, "%d", p->index); break;
    case 1: av_strlcat(s, p->parent_name, 16); break;
    default: av_strlcatf(s, 16, ":%s", p->dec_ctx->codec->name); break;
    }
    return true;
}

bool vdec_worker_set_name(uint64_t name)
{
    ff_thread_setname((const char *)(uintptr_t)name);
    return true;
}

bool vdec_worker_name_thread(uint64_t dp)
{
    dec_thread_set_name((DecoderPriv *)(uintptr_t)dp);
    return true;
}

bool vdec_worker_opaque_data(uint64_t pkt, uint64_t *opaque)
{
    *opaque = (uintptr_t)((AVPacket *)(uintptr_t)pkt)->opaque_ref;
    return true;
}

bool vdec_worker_packet_parameters(uint64_t opaque, uint64_t *par)
{
    *par = (uintptr_t)((FrameData *)((AVBufferRef *)(uintptr_t)opaque)->data)->par_enc;
    return true;
}

bool vdec_worker_loopback_opts(uint64_t dp, uint64_t pkt, uint64_t opts, uint64_t par, uint64_t *codec)
{
    DecoderPriv *p = (DecoderPriv *)(uintptr_t)dp;
    DecoderOpts *o = (DecoderOpts *)(uintptr_t)opts;
    o->par = (AVCodecParameters *)(uintptr_t)par;
    o->time_base = ((AVPacket *)(uintptr_t)pkt)->time_base;
    o->codec = p->standalone_init.codec;
    *codec = (uintptr_t)o->codec;
    return true;
}

bool vdec_worker_lookup_codec(uint64_t opts, uint64_t *codec)
{
    DecoderOpts *o = (DecoderOpts *)(uintptr_t)opts;
    o->codec = avcodec_find_decoder(o->par->codec_id);
    *codec = (uintptr_t)o->codec;
    return true;
}

bool vdec_worker_open_loopback(uint64_t dp, uint64_t opts, uint64_t name, uint64_t *code)
{
    DecoderPriv *p = (DecoderPriv *)(uintptr_t)dp;
    DecoderOpts *o = (DecoderOpts *)(uintptr_t)opts;
    char *s = (char *)(uintptr_t)name;
    snprintf(s, 16, "dec%d", p->index);
    o->name = s;
    *code = dec_open(p, &p->standalone_init.opts, o, NULL);
    return true;
}

bool vdec_worker_scratch(uint64_t thread, uint64_t *pkt, uint64_t *frame)
{
    DecThreadContext *t = (DecThreadContext *)(uintptr_t)thread;
    *pkt = (uintptr_t)t->pkt;
    *frame = (uintptr_t)t->frame;
    return true;
}

bool vdec_worker_receive_packet(uint64_t dp, uint64_t pkt, uint64_t *status)
{
    DecoderPriv *p = (DecoderPriv *)(uintptr_t)dp;
    *status = sch_dec_receive(p->sch, p->sch_idx, (AVPacket *)(uintptr_t)pkt);
    return true;
}

bool vdec_worker_packet_fields(uint64_t pkt, uint64_t *buf, uint64_t *side, uint64_t *opaque)
{
    AVPacket *p = (AVPacket *)(uintptr_t)pkt;
    *buf = (uintptr_t)p->buf;
    *side = p->side_data_elems;
    *opaque = (uintptr_t)p->opaque;
    return true;
}

bool vdec_worker_context(uint64_t dp, uint64_t *codec)
{
    *codec = (uintptr_t)((DecoderPriv *)(uintptr_t)dp)->dec_ctx;
    return true;
}

bool vdec_worker_standalone_open(uint64_t dp, uint64_t pkt, uint64_t *code)
{
    *code = dec_standalone_open((DecoderPriv *)(uintptr_t)dp,(AVPacket *)(uintptr_t)pkt);
    return true;
}

bool vdec_worker_decode_packet(uint64_t dp, uint64_t pkt, uint64_t frame, uint64_t *code)
{
    *code = packet_decode((DecoderPriv *)(uintptr_t)dp,(AVPacket *)(uintptr_t)pkt,(AVFrame *)(uintptr_t)frame);
    return true;
}

bool vdec_worker_packet_unref(uint64_t pkt)
{
    av_packet_unref((AVPacket *)(uintptr_t)pkt);
    return true;
}

bool vdec_worker_end_pts(uint64_t dp, uint64_t *pts, uint64_t *duration)
{
    DecoderPriv *p = (DecoderPriv *)(uintptr_t)dp;
    *pts = p->last_frame_pts;
    *duration = p->last_frame_duration_est;
    return true;
}

bool vdec_worker_flush_pts(uint64_t dp, uint64_t pkt, uint64_t pts)
{
    DecoderPriv *p = (DecoderPriv *)(uintptr_t)dp;
    AVPacket *f = (AVPacket *)(uintptr_t)pkt;
    f->pts = pts;
    f->time_base = p->last_frame_tb;
    return true;
}

bool vdec_worker_flush(uint64_t dp)
{
    avcodec_flush_buffers(((DecoderPriv *)(uintptr_t)dp)->dec_ctx);
    return true;
}

bool vdec_worker_eof_frame(uint64_t dp, uint64_t frame, uint64_t pts)
{
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    f->opaque = (void *)(intptr_t)FRAME_OPAQUE_EOF;
    f->pts = (int64_t)pts;
    f->time_base = ((DecoderPriv *)(uintptr_t)dp)->last_frame_tb;
    return true;
}

bool vdec_worker_error_count(uint64_t dp, uint64_t *errors)
{
    *errors = ((DecoderPriv *)(uintptr_t)dp)->dec.decode_errors;
    return true;
}

bool vdec_worker_rate_over(uint64_t bits, uint64_t *over)
{
    *over = av_int2float((uint32_t)bits) > max_error_rate;
    return true;
}

bool vdec_worker_close_codec(uint64_t dp)
{
    avcodec_free_context(&((DecoderPriv *)(uintptr_t)dp)->dec_ctx);
    return true;
}

bool vdec_worker_message(uint64_t dp, uint64_t event, uint64_t a, uint64_t b)
{
    DecoderPriv *p = (DecoderPriv *)(uintptr_t)dp;
    switch (event) {
    case 0: av_log(p, AV_LOG_FATAL, "A decoder returned an unexpected error code. This is a bug, please report it.\n"); break;
    case 1: av_log(p, AV_LOG_ERROR, "Error submitting %s to decoder: %s\n", a ? "packet" : "EOF", av_err2str((int)b)); break;
    case 2: av_log(p, AV_LOG_ERROR, "Decoding error: %s\n", av_err2str((int)a)); break;
    case 3: av_log(p, a ? AV_LOG_FATAL : AV_LOG_WARNING, "corrupt decoded frame\n"); break;
    case 4: av_log(p, AV_LOG_FATAL, "Error while processing the decoded data\n"); break;
    case 5: {
        const AVCodecDescriptor *d = avcodec_descriptor_get(((AVCodecParameters *)(uintptr_t)a)->codec_id);
        av_log(p, AV_LOG_ERROR, "Cannot find a decoder for codec ID '%s'\n", d ? d->name : "?");
        break;
    }
    case 6: av_log(p, AV_LOG_VERBOSE, "Decoder thread received %s packet\n", a ? "flush" : "EOF"); break;
    case 7: av_log(p, AV_LOG_ERROR, "Cannot initialize a standalone decoder\n"); break;
    case 8: av_log(p, AV_LOG_VERBOSE, "Decoder returned EOF, %s\n", a ? "resetting" : "finishing"); break;
    case 9: av_log(p, AV_LOG_ERROR, "Error processing packet in decoder: %s\n", av_err2str((int)a)); break;
    case 10: av_log(p, AV_LOG_FATAL, "Error signalling EOF timestamp: %s\n", av_err2str((int)a)); break;
    case 11: av_log(p, AV_LOG_FATAL, "Decode error rate %g exceeds maximum %g\n", av_int2float((uint32_t)a), max_error_rate); break;
    case 12: av_log(p, AV_LOG_VERBOSE, "Decode error rate %g\n", av_int2float((uint32_t)a)); break;
    }
    return true;
}
