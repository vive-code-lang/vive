/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native FFmpeg object and library operations for the checked filter graph. */

bool venc_frame_metadata(uint64_t frame, uint64_t *data)
{
    *data = (uintptr_t)frame_data((AVFrame *)(uintptr_t)frame);
    return true;
}

bool venc_stamp(uint64_t data, uint64_t output)
{
    ((FrameData *)(uintptr_t)data)->wallclock[output ? LATENCY_PROBE_ENC_POST : LATENCY_PROBE_ENC_PRE] = av_gettime_relative();
    return true;
}

bool venc_stats_enabled(uint64_t ost, uint64_t post, uint64_t *yes)
{
    OutputStream *s = (OutputStream *)(uintptr_t)ost;
    *yes = !!(post ? s->enc_stats_post.io : s->enc_stats_pre.io);
    return true;
}

bool venc_stats(uint64_t ost, uint64_t frame, uint64_t pkt, uint64_t post)
{
    OutputStream *s = (OutputStream *)(uintptr_t)ost;
    enc_stats_write(s, post ? &s->enc_stats_post : &s->enc_stats_pre, (AVFrame *)(uintptr_t)frame, (AVPacket *)(uintptr_t)pkt,
                    post ? ep_from_enc(s->enc)->packets_encoded : s->enc->frames_encoded);
    return true;
}

bool venc_accepted_frame(uint64_t ost, uint64_t frame)
{
    Encoder *e = ((OutputStream *)(uintptr_t)ost)->enc;
    e->frames_encoded++;
    e->samples_encoded += ((AVFrame *)(uintptr_t)frame)->nb_samples;
    return true;
}

bool venc_debug(uint64_t *yes)
{
    *yes = debug_ts;
    return true;
}

bool venc_debug_frame(uint64_t ost, uint64_t frame)
{
    Encoder *e = ((OutputStream *)(uintptr_t)ost)->enc;
    AVCodecContext *c = e->enc_ctx;
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    av_log(e, AV_LOG_INFO, "encoder <- type:%s frame_pts:%s frame_pts_time:%s time_base:%d/%d\n",
           av_get_media_type_string(c->codec_type), av_ts2str(f->pts), av_ts2timestr(f->pts, &c->time_base),
           c->time_base.num, c->time_base.den);
    return true;
}

bool venc_aspects(uint64_t ost, uint64_t frame, uint64_t *requested, uint64_t *sample)
{
    *requested = ((OutputStream *)(uintptr_t)ost)->frame_aspect_ratio.num;
    *sample = ((AVFrame *)(uintptr_t)frame)->sample_aspect_ratio.num;
    return true;
}

bool venc_set_aspect(uint64_t ost, uint64_t frame)
{
    ((OutputStream *)(uintptr_t)ost)->enc->enc_ctx->sample_aspect_ratio = ((AVFrame *)(uintptr_t)frame)->sample_aspect_ratio;
    return true;
}

bool venc_begin_benchmark(void)
{
    update_benchmark(NULL);
    return true;
}

bool venc_submit(uint64_t ost, uint64_t frame, uint64_t *code)
{
    *code = avcodec_send_frame(((OutputStream *)(uintptr_t)ost)->enc->enc_ctx, (AVFrame *)(uintptr_t)frame);
    return true;
}

bool venc_submit_error(uint64_t ost)
{
    Encoder *e = ((OutputStream *)(uintptr_t)ost)->enc;
    av_log(e, AV_LOG_ERROR, "Error submitting %s frame to the encoder\n", av_get_media_type_string(e->enc_ctx->codec_type));
    return true;
}

bool venc_unref_packet(uint64_t pkt)
{
    av_packet_unref((AVPacket *)(uintptr_t)pkt);
    return true;
}

bool venc_receive_packet(uint64_t ost, uint64_t pkt, uint64_t *code)
{
    *code = avcodec_receive_packet(((OutputStream *)(uintptr_t)ost)->enc->enc_ctx, (AVPacket *)(uintptr_t)pkt);
    return true;
}

bool venc_benchmark(uint64_t ost, uint64_t frame)
{
    OutputStream *s = (OutputStream *)(uintptr_t)ost;
    update_benchmark("%s_%s %d.%d", frame ? "encode" : "flush", av_get_media_type_string(s->enc->enc_ctx->codec_type),
                     s->file->index, s->index);
    return true;
}

bool venc_packet_base(uint64_t ost, uint64_t pkt)
{
    ((AVPacket *)(uintptr_t)pkt)->time_base = ((OutputStream *)(uintptr_t)ost)->enc->enc_ctx->time_base;
    return true;
}

bool venc_pass_log(uint64_t ost)
{
    OutputStream *s = (OutputStream *)(uintptr_t)ost;
    if (s->logfile && s->enc->enc_ctx->stats_out)
        fprintf(s->logfile, "%s", s->enc->enc_ctx->stats_out);
    return true;
}

bool venc_assert_frame(uint64_t frame)
{
    av_assert0(frame);
    return true;
}

bool venc_encoding_error(uint64_t ost)
{
    Encoder *e = ((OutputStream *)(uintptr_t)ost)->enc;
    av_log(e, AV_LOG_ERROR, "%s encoding failed\n", av_get_media_type_string(e->enc_ctx->codec_type));
    return true;
}

bool venc_packet_metadata(uint64_t pkt, uint64_t *data)
{
    *data = (uintptr_t)packet_data((AVPacket *)(uintptr_t)pkt);
    return true;
}

bool venc_clear_parameters(uint64_t data)
{
    avcodec_parameters_free(&((FrameData *)(uintptr_t)data)->par_enc);
    return true;
}

bool venc_loopback_state(uint64_t ost, uint64_t *attach, uint64_t *count)
{
    EncoderPriv *p = ep_from_enc(((OutputStream *)(uintptr_t)ost)->enc);
    *attach = p->attach_par;
    *count = p->packets_encoded;
    return true;
}

bool venc_new_parameters(uint64_t data, uint64_t *ok)
{
    *ok = !!(((FrameData *)(uintptr_t)data)->par_enc = avcodec_parameters_alloc());
    return true;
}

bool venc_copy_parameters(uint64_t ost, uint64_t data, uint64_t *code)
{
    *code = avcodec_parameters_from_context(((FrameData *)(uintptr_t)data)->par_enc, ((OutputStream *)(uintptr_t)ost)->enc->enc_ctx);
    return true;
}

bool venc_trust_packet(uint64_t pkt)
{
    ((AVPacket *)(uintptr_t)pkt)->flags |= AV_PKT_FLAG_TRUSTED;
    return true;
}

bool venc_video_stats(uint64_t ost, uint64_t pkt, uint64_t *code)
{
    *code = update_video_stats((OutputStream *)(uintptr_t)ost, (AVPacket *)(uintptr_t)pkt, !!vstats_filename);
    return true;
}

bool venc_debug_packet(uint64_t ost, uint64_t pkt)
{
    Encoder *e = ((OutputStream *)(uintptr_t)ost)->enc;
    AVCodecContext *c = e->enc_ctx;
    AVPacket *p = (AVPacket *)(uintptr_t)pkt;
    av_log(e, AV_LOG_INFO, "encoder -> type:%s pkt_pts:%s pkt_pts_time:%s pkt_dts:%s pkt_dts_time:%s duration:%s duration_time:%s\n",
           av_get_media_type_string(c->codec_type), av_ts2str(p->pts), av_ts2timestr(p->pts, &c->time_base),
           av_ts2str(p->dts), av_ts2timestr(p->dts, &c->time_base), av_ts2str(p->duration), av_ts2timestr(p->duration, &c->time_base));
    return true;
}

bool venc_accepted_packet(uint64_t ost, uint64_t pkt)
{
    EncoderPriv *p = ep_from_enc(((OutputStream *)(uintptr_t)ost)->enc);
    p->data_size += ((AVPacket *)(uintptr_t)pkt)->size;
    p->packets_encoded++;
    return true;
}

bool venc_send_packet(uint64_t ost, uint64_t pkt, uint64_t *code)
{
    EncoderPriv *p = ep_from_enc(((OutputStream *)(uintptr_t)ost)->enc);
    *code = sch_enc_send(p->sch, p->sch_idx, (AVPacket *)(uintptr_t)pkt);
    return true;
}
