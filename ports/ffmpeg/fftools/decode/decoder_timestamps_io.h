/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native FFmpeg object and library operations for the checked decoder. */

bool vdec_timestamps_rate_state(uint64_t dp, uint64_t frame, uint64_t *num, uint64_t *den, uint64_t *previous, uint64_t *rate)
{
    DecoderPriv *p = (DecoderPriv *)(uintptr_t)dp;
    *num = p->last_frame_tb.num;
    *den = p->last_frame_tb.den;
    *previous = p->last_frame_sample_rate;
    *rate = ((AVFrame *)(uintptr_t)frame)->sample_rate;
    return true;
}

bool vdec_timestamps_gcd(uint64_t a, uint64_t b, uint64_t *value)
{
    *value = av_gcd((int64_t)a, (int64_t)b);
    return true;
}

bool vdec_timestamps_rate_warning(uint64_t dp, uint64_t old, uint64_t current)
{
    av_log((void *)(uintptr_t)dp, AV_LOG_WARNING,
           "Audio timestamps cannot be represented exactly after sample rate change: %d -> %d\n", (int)old, (int)current);
    return true;
}

bool vdec_timestamps_frame_tb(uint64_t frame, uint64_t *num, uint64_t *den)
{
    AVRational tb = ((AVFrame *)(uintptr_t)frame)->time_base;
    *num = tb.num;
    *den = tb.den;
    return true;
}

bool vdec_timestamps_history(uint64_t dp, uint64_t *pts, uint64_t *duration)
{
    DecoderPriv *p = (DecoderPriv *)(uintptr_t)dp;
    *pts = p->last_frame_pts;
    *duration = p->last_frame_duration_est;
    return true;
}

bool vdec_timestamps_rescale(uint64_t value, uint64_t an, uint64_t ad, uint64_t bn, uint64_t bd, uint64_t *scaled)
{
    *scaled = av_rescale_q((int64_t)value, (AVRational){(int)an,(int)ad}, (AVRational){(int)bn,(int)bd});
    return true;
}

bool vdec_timestamps_rescale_up(uint64_t value, uint64_t an, uint64_t ad, uint64_t bn, uint64_t bd, uint64_t *scaled)
{
    *scaled = av_rescale_q_rnd((int64_t)value, (AVRational){(int)an,(int)ad}, (AVRational){(int)bn,(int)bd}, AV_ROUND_UP);
    return true;
}

bool vdec_timestamps_store_history(uint64_t dp, uint64_t pts, uint64_t duration)
{
    DecoderPriv *p = (DecoderPriv *)(uintptr_t)dp;
    p->last_frame_pts = (int64_t)pts;
    p->last_frame_duration_est = (int64_t)duration;
    return true;
}

bool vdec_timestamps_store_rate(uint64_t dp, uint64_t den, uint64_t rate)
{
    DecoderPriv *p = (DecoderPriv *)(uintptr_t)dp;
    p->last_frame_tb = (AVRational){1, (int)den};
    p->last_frame_sample_rate = rate;
    return true;
}

bool vdec_timestamps_update(uint64_t dp, uint64_t frame, uint64_t *num, uint64_t *den)
{
    AVRational t = audio_samplerate_update((DecoderPriv *)(uintptr_t)dp, (AVFrame *)(uintptr_t)frame);
    *num = t.num;
    *den = t.den;
    return true;
}

bool vdec_timestamps_pts(uint64_t frame, uint64_t *pts)
{
    *pts = ((AVFrame *)(uintptr_t)frame)->pts;
    return true;
}

bool vdec_timestamps_stamp(uint64_t frame, uint64_t pts, uint64_t num, uint64_t den)
{
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    f->pts = (int64_t)pts;
    f->time_base = (AVRational){(int)num,(int)den};
    return true;
}

bool vdec_timestamps_reset_delta(uint64_t dp)
{
    ((DecoderPriv *)(uintptr_t)dp)->last_filter_in_rescale_delta = AV_NOPTS_VALUE;
    return true;
}

bool vdec_timestamps_delta(uint64_t dp, uint64_t frame, uint64_t num, uint64_t den, uint64_t *value)
{
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    AVRational t = {(int)num,(int)den};
    *value = av_rescale_delta(f->time_base, f->pts, t, f->nb_samples,
                              &((DecoderPriv *)(uintptr_t)dp)->last_filter_in_rescale_delta, t);
    return true;
}

bool vdec_timestamps_samples(uint64_t frame, uint64_t *samples, uint64_t *rate)
{
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    *samples = f->nb_samples;
    *rate = f->sample_rate;
    return true;
}

bool vdec_timestamps_set_duration(uint64_t frame, uint64_t duration)
{
    ((AVFrame *)(uintptr_t)frame)->duration = (int64_t)duration;
    return true;
}

bool vdec_timestamps_duration_state(uint64_t dp, uint64_t frame, uint64_t *flags, uint64_t *pts, uint64_t *duration)
{
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    *flags = ((DecoderPriv *)(uintptr_t)dp)->flags;
    *pts = f->pts;
    *duration = f->duration;
    return true;
}

bool vdec_timestamps_codec_rate(uint64_t dp, uint64_t *num, uint64_t *den)
{
    AVRational r = ((DecoderPriv *)(uintptr_t)dp)->dec_ctx->framerate;
    *num = r.num;
    *den = r.den;
    return true;
}

bool vdec_timestamps_fields(uint64_t frame, uint64_t num, uint64_t den, uint64_t *duration)
{
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    AVRational r = av_mul_q((AVRational){(int)num,(int)den}, (AVRational){2,1});
    *duration = av_rescale_q(f->repeat_pict + 2, av_inv_q(r), f->time_base);
    return true;
}

bool vdec_timestamps_input_rate(uint64_t dp, uint64_t *num, uint64_t *den)
{
    AVRational r = ((DecoderPriv *)(uintptr_t)dp)->framerate_in;
    *num = r.num;
    *den = r.den;
    return true;
}

bool vdec_timestamps_formats(uint64_t codec, uint64_t frame, uint64_t *current, uint64_t *desired)
{
    AVCodecContext *c = (AVCodecContext *)(uintptr_t)codec;
    *current = ((AVFrame *)(uintptr_t)frame)->format;
    *desired = ((DecoderPriv *)c->opaque)->hwaccel_output_format;
    return true;
}

bool vdec_timestamps_new_frame(uint64_t *frame)
{
    *frame = (uintptr_t)av_frame_alloc();
    return true;
}

bool vdec_timestamps_set_format(uint64_t frame, uint64_t fmt)
{
    ((AVFrame *)(uintptr_t)frame)->format = (int)fmt;
    return true;
}

bool vdec_timestamps_hw_transfer(uint64_t out, uint64_t input, uint64_t *code)
{
    *code = av_hwframe_transfer_data((AVFrame *)(uintptr_t)out,(AVFrame *)(uintptr_t)input,0);
    return true;
}

bool vdec_timestamps_transfer_log(uint64_t codec, uint64_t code)
{
    av_log((void *)(uintptr_t)codec,AV_LOG_ERROR,"Failed to transfer data to output frame: %d.\n",(int)code);
    return true;
}

bool vdec_timestamps_copy_props(uint64_t out, uint64_t input, uint64_t *code)
{
    *code = av_frame_copy_props((AVFrame *)(uintptr_t)out, (AVFrame *)(uintptr_t)input);
    return true;
}

bool vdec_timestamps_unref(uint64_t frame)
{
    av_frame_unref((AVFrame *)(uintptr_t)frame);
    return true;
}

bool vdec_timestamps_move_ref(uint64_t out, uint64_t input)
{
    av_frame_move_ref((AVFrame *)(uintptr_t)out,(AVFrame *)(uintptr_t)input);
    return true;
}

bool vdec_timestamps_free_frame(uint64_t frame)
{
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    av_frame_free(&f);
    return true;
}

bool vdec_timestamps_video_options(uint64_t dp, uint64_t frame, uint64_t *flags, uint64_t *top, uint64_t *format, uint64_t *hardware)
{
    DecoderPriv *p = (DecoderPriv *)(uintptr_t)dp;
    *flags = p->flags;
    *top = FFMPEG_OPT_TOP;
    *format = ((AVFrame *)(uintptr_t)frame)->format;
    *hardware = p->hwaccel_pix_fmt;
    return true;
}

bool vdec_timestamps_top_first(uint64_t dp, uint64_t frame)
{
    av_log((void *)(uintptr_t)dp, AV_LOG_WARNING, "-top is deprecated, use the setfield filter instead\n");
    ((AVFrame *)(uintptr_t)frame)->flags |= AV_FRAME_FLAG_TOP_FIELD_FIRST;
    return true;
}

bool vdec_timestamps_retrieve(uint64_t dp, uint64_t frame, uint64_t *code)
{
    *code = hwaccel_retrieve_data(((DecoderPriv *)(uintptr_t)dp)->dec_ctx, (AVFrame *)(uintptr_t)frame);
    return true;
}

bool vdec_timestamps_best_pts(uint64_t frame, uint64_t *pts)
{
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    f->pts = f->best_effort_timestamp;
    *pts = f->pts;
    return true;
}

bool vdec_timestamps_estimated(uint64_t dp, uint64_t frame, uint64_t *duration)
{
    *duration = video_duration_estimate((DecoderPriv *)(uintptr_t)dp,(AVFrame *)(uintptr_t)frame);
    return true;
}

bool vdec_timestamps_video_history(uint64_t dp, uint64_t frame, uint64_t duration)
{
    DecoderPriv *p = (DecoderPriv *)(uintptr_t)dp;
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    p->last_frame_duration_est = (int64_t)duration;
    p->last_frame_pts = f->pts;
    p->last_frame_tb = f->time_base;
    return true;
}

bool vdec_timestamps_set_pts(uint64_t frame, uint64_t pts)
{
    ((AVFrame *)(uintptr_t)frame)->pts = (int64_t)pts;
    return true;
}

bool vdec_timestamps_debug_ts_enabled(uint64_t *enabled)
{
    *enabled = debug_ts;
    return true;
}

bool vdec_timestamps_debug_video(uint64_t decoder, uint64_t handle)
{
    DecoderPriv *dp = (DecoderPriv *)(uintptr_t)decoder;
    AVFrame *frame = (AVFrame *)(uintptr_t)handle;
    av_log(dp, AV_LOG_INFO,
                   "decoder -> pts:%s pts_time:%s "
                   "pkt_dts:%s pkt_dts_time:%s "
                   "duration:%s duration_time:%s "
                   "keyframe:%d frame_type:%d time_base:%d/%d\n",
                   av_ts2str(frame->pts),
                   av_ts2timestr(frame->pts, &frame->time_base),
                   av_ts2str(frame->pkt_dts),
                   av_ts2timestr(frame->pkt_dts, &frame->time_base),
                   av_ts2str(frame->duration),
                   av_ts2timestr(frame->duration, &frame->time_base),
                   !!(frame->flags & AV_FRAME_FLAG_KEY), frame->pict_type,
                   frame->time_base.num, frame->time_base.den);
    return true;
}

bool vdec_timestamps_apply_options(uint64_t dp, uint64_t *sar, uint64_t *crop)
{
    DecoderPriv *p = (DecoderPriv *)(uintptr_t)dp;
    *sar = p->sar_override.num;
    *crop = p->apply_cropping;
    return true;
}

bool vdec_timestamps_set_sar(uint64_t dp, uint64_t frame)
{
    ((AVFrame *)(uintptr_t)frame)->sample_aspect_ratio = ((DecoderPriv *)(uintptr_t)dp)->sar_override;
    return true;
}

bool vdec_timestamps_crop(uint64_t frame, uint64_t *code)
{
    *code = av_frame_apply_cropping((AVFrame *)(uintptr_t)frame, AV_FRAME_CROP_UNALIGNED);
    return true;
}

bool vdec_timestamps_crop_log(uint64_t dp)
{
    av_log((void *)(uintptr_t)dp, AV_LOG_ERROR, "Error applying decoder cropping\n");
    return true;
}

bool vdec_timestamps_opaque(uint64_t frame, uint64_t *value)
{
    *value = (uintptr_t)((AVFrame *)(uintptr_t)frame)->opaque;
    return true;
}
