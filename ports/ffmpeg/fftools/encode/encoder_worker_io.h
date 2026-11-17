/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native FFmpeg object and library operations for the checked filter graph. */

bool venc_scratch_clear(uint64_t et)
{
    memset((EncoderThread *)(uintptr_t)et, 0, sizeof(EncoderThread));
    return true;
}

bool venc_scratch_frame(uint64_t et, uint64_t *ok)
{
    *ok = !!(((EncoderThread *)(uintptr_t)et)->frame = av_frame_alloc());
    return true;
}

bool venc_scratch_packet(uint64_t et, uint64_t *ok)
{
    *ok = !!(((EncoderThread *)(uintptr_t)et)->pkt = av_packet_alloc());
    return true;
}

bool venc_scratch_release(uint64_t et)
{
    enc_thread_uninit((EncoderThread *)(uintptr_t)et);
    return true;
}

bool venc_start_scratch(uint64_t et, uint64_t *code)
{
    *code = enc_thread_init((EncoderThread *)(uintptr_t)et);
    return true;
}

bool venc_open_subtitle(uint64_t ost, uint64_t *code)
{
    *code = enc_open((OutputStream *)(uintptr_t)ost, NULL);
    return true;
}

bool venc_receive(uint64_t ost, uint64_t et, uint64_t *code)
{
    EncoderPriv *p = ep_from_enc(((OutputStream *)(uintptr_t)ost)->enc);
    *code = sch_enc_receive(p->sch, p->sch_idx, ((EncoderThread *)(uintptr_t)et)->frame);
    return true;
}

bool venc_opened(uint64_t ost, uint64_t *yes)
{
    *yes = ep_from_enc(((OutputStream *)(uintptr_t)ost)->enc)->opened;
    return true;
}

bool venc_name(uint64_t ost)
{
    enc_thread_set_name((OutputStream *)(uintptr_t)ost);
    return true;
}

bool venc_process(uint64_t ost, uint64_t et, uint64_t flush, uint64_t *code)
{
    EncoderThread *t = (EncoderThread *)(uintptr_t)et;
    *code = frame_encode((OutputStream *)(uintptr_t)ost, flush ? NULL : t->frame, t->pkt);
    return true;
}

bool venc_release_refs(uint64_t et)
{
    EncoderThread *t = (EncoderThread *)(uintptr_t)et;
    av_packet_unref(t->pkt);
    av_frame_unref(t->frame);
    return true;
}

bool venc_thread_log(uint64_t ost, uint64_t event, uint64_t code)
{
    Encoder *e = ((OutputStream *)(uintptr_t)ost)->enc;
    switch (event) {
    case 0: av_log(e, AV_LOG_VERBOSE, "Encoder thread received EOF\n"); break;
    case 1: av_log(e, AV_LOG_ERROR, "Could not open encoder before EOF\n"); break;
    case 2: av_log(e, AV_LOG_ERROR, "Error receiving a frame for encoding: %s\n", av_err2str((int)code)); break;
    case 3: av_log(e, AV_LOG_VERBOSE, "Encoder returned EOF, finishing\n"); break;
    case 4: av_log(e, AV_LOG_ERROR, "Error encoding a frame: %s\n", av_err2str((int)code)); break;
    case 5: av_log(e, AV_LOG_ERROR, "Error flushing encoder: %s\n", av_err2str((int)code)); break;
    }
    return true;
}

bool venc_recording_limit(uint64_t ost, uint64_t *limit)
{
    *limit = ((OutputStream *)(uintptr_t)ost)->file->recording_time;
    return true;
}

bool venc_compare_limit(uint64_t stamp, uint64_t tb, uint64_t limit, uint64_t *order)
{
    *order = av_compare_ts((int64_t)stamp, *(AVRational *)(uintptr_t)tb, (int64_t)limit, AV_TIME_BASE_Q);
    return true;
}

bool venc_key_fields(uint64_t kf, uint64_t frame, uint64_t *reference, uint64_t *pts, uint64_t *index, uint64_t *count)
{
    KeyframeForceCtx *k = (KeyframeForceCtx *)(uintptr_t)kf;
    *reference = k->ref_pts;
    *pts = ((AVFrame *)(uintptr_t)frame)->pts;
    *index = k->index;
    *count = k->nb_pts;
    return true;
}

bool venc_set_reference(uint64_t kf, uint64_t pts)
{
    ((KeyframeForceCtx *)(uintptr_t)kf)->ref_pts = (int64_t)pts;
    return true;
}

bool venc_seconds(uint64_t delta, uint64_t frame, uint64_t *bits)
{
    *bits = av_double2int((int64_t)delta * av_q2d(((AVFrame *)(uintptr_t)frame)->time_base));
    return true;
}

bool venc_key_due(uint64_t kf, uint64_t frame, uint64_t index, uint64_t *order)
{
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    *order = av_compare_ts(f->pts, f->time_base, ((KeyframeForceCtx *)(uintptr_t)kf)->pts[index], AV_TIME_BASE_Q);
    return true;
}

bool venc_next_key(uint64_t kf)
{
    ((KeyframeForceCtx *)(uintptr_t)kf)->index++;
    return true;
}

bool venc_key_options(uint64_t kf, uint64_t *expression, uint64_t *mode)
{
    KeyframeForceCtx *k = (KeyframeForceCtx *)(uintptr_t)kf;
    *expression = !!k->pexpr;
    *mode = k->type;
    return true;
}

bool venc_evaluate(uint64_t logctx, uint64_t kf, uint64_t time, uint64_t *chosen)
{
    KeyframeForceCtx *k = (KeyframeForceCtx *)(uintptr_t)kf;
    double value;
    k->expr_const_values[FKF_T] = av_int2double(time);
    value = av_expr_eval(k->pexpr, k->expr_const_values, NULL);
    av_log((void *)(uintptr_t)logctx, AV_LOG_TRACE,
           "force_key_frame: n:%f n_forced:%f prev_forced_n:%f t:%f prev_forced_t:%f -> res:%f\n",
           k->expr_const_values[FKF_N], k->expr_const_values[FKF_N_FORCED], k->expr_const_values[FKF_PREV_FORCED_N],
           k->expr_const_values[FKF_T], k->expr_const_values[FKF_PREV_FORCED_T], value);
    *chosen = !!value;
    return true;
}

bool venc_next_expression(uint64_t kf)
{
    ((KeyframeForceCtx *)(uintptr_t)kf)->expr_const_values[FKF_N] += 1;
    return true;
}

bool venc_accept_expression(uint64_t kf)
{
    KeyframeForceCtx *k = (KeyframeForceCtx *)(uintptr_t)kf;
    k->expr_const_values[FKF_PREV_FORCED_N] = k->expr_const_values[FKF_N] - 1;
    k->expr_const_values[FKF_PREV_FORCED_T] = k->expr_const_values[FKF_T];
    k->expr_const_values[FKF_N_FORCED] += 1;
    return true;
}

bool venc_source_key(uint64_t frame, uint64_t *yes)
{
    *yes = !!(((AVFrame *)(uintptr_t)frame)->flags & AV_FRAME_FLAG_KEY);
    return true;
}

bool venc_scene_key(uint64_t frame, uint64_t *yes)
{
    *yes = !!av_dict_get(((AVFrame *)(uintptr_t)frame)->metadata, "lavfi.scd.time", NULL, 0);
    return true;
}

bool venc_key_log(uint64_t logctx, uint64_t time)
{
    av_log((void *)(uintptr_t)logctx, AV_LOG_DEBUG, "Forced keyframe at time %f\n", av_int2double(time));
    return true;
}

bool venc_subtitle_data(uint64_t frame, uint64_t *sub, uint64_t *count)
{
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    AVSubtitle *s = f->buf[0] ? (AVSubtitle *)f->buf[0]->data : NULL;
    *sub = (uintptr_t)s;
    *count = s ? s->num_rects : 0;
    return true;
}

bool venc_encode_subtitle(uint64_t ost, uint64_t sub, uint64_t pkt, uint64_t *code)
{
    OutputStream *s = (OutputStream *)(uintptr_t)ost;
    *code = do_subtitle_out(s->file, s, (AVSubtitle *)(uintptr_t)sub, (AVPacket *)(uintptr_t)pkt);
    return true;
}

bool venc_in_recording(uint64_t ost, uint64_t frame, uint64_t *allowed)
{
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    *allowed = check_recording_time((OutputStream *)(uintptr_t)ost, f->pts, f->time_base);
    return true;
}

bool venc_video_quality(uint64_t ost, uint64_t frame)
{
    ((AVFrame *)(uintptr_t)frame)->quality = ((OutputStream *)(uintptr_t)ost)->enc->enc_ctx->global_quality;
    return true;
}

bool venc_force_key(uint64_t ost, uint64_t frame)
{
    OutputStream *s = (OutputStream *)(uintptr_t)ost;
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    f->pict_type = forced_kf_apply(s->enc, &s->kf, f);
    return true;
}

bool venc_apply_field_order(uint64_t ost, uint64_t frame)
{
    #if FFMPEG_OPT_TOP
    OutputStream *s = (OutputStream *)(uintptr_t)ost;
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    if (s->top_field_first >= 0) {
        f->flags &= ~AV_FRAME_FLAG_TOP_FIELD_FIRST;
        f->flags |= AV_FRAME_FLAG_TOP_FIELD_FIRST * !!s->top_field_first;
    }
    #endif
    return true;
}

bool venc_channels(uint64_t ost, uint64_t frame, uint64_t *flexible, uint64_t *current, uint64_t *next)
{
    AVCodecContext *c = ((OutputStream *)(uintptr_t)ost)->enc->enc_ctx;
    *flexible = !!(c->codec->capabilities & AV_CODEC_CAP_PARAM_CHANGE);
    *current = c->ch_layout.nb_channels;
    *next = ((AVFrame *)(uintptr_t)frame)->ch_layout.nb_channels;
    return true;
}

bool venc_channel_change(uint64_t ost)
{
    av_log(((OutputStream *)(uintptr_t)ost)->enc, AV_LOG_ERROR, "Audio channel count changed and encoder does not support parameter changes\n");
    return true;
}

bool venc_encode(uint64_t ost, uint64_t frame, uint64_t pkt, uint64_t *code)
{
    OutputStream *s = (OutputStream *)(uintptr_t)ost;
    *code = encode_frame(s->file, s, (AVFrame *)(uintptr_t)frame, (AVPacket *)(uintptr_t)pkt);
    return true;
}
