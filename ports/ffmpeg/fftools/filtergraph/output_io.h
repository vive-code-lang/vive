/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native FFmpeg object and library operations for the checked filter graph. */

bool vfg_out_timebase_option(uint64_t output, uint64_t *type, uint64_t *num, uint64_t *den)
{
    OutputFilterPriv *p = (OutputFilterPriv *)(uintptr_t)output;
    *type = p->ofilter.type;
    *num = p->enc_timebase.num;
    *den = p->enc_timebase.den;
    return true;
}

bool vfg_out_decoder_timebase(uint64_t frame, uint64_t *num, uint64_t *den)
{
    const FrameData *fd = frame_data_c((AVFrame *)(uintptr_t)frame);
    *num = fd->dec.tb.num;
    *den = fd->dec.tb.den;
    return true;
}

bool vfg_out_frame_timebase(uint64_t frame, uint64_t *num, uint64_t *den)
{
    AVRational tb = ((AVFrame *)(uintptr_t)frame)->time_base;
    *num = tb.num;
    *den = tb.den;
    return true;
}

bool vfg_out_sample_rate(uint64_t frame, uint64_t *rate)
{
    *rate = ((AVFrame *)(uintptr_t)frame)->sample_rate;
    return true;
}

bool vfg_out_fps_options(uint64_t output, uint64_t *num, uint64_t *den, uint64_t *maxnum, uint64_t *maxden, uint64_t *method)
{
    FPSConvContext *fps = &((OutputFilterPriv *)(uintptr_t)output)->fps;
    *num = fps->framerate.num;
    *den = fps->framerate.den;
    *maxnum = fps->framerate_max.num;
    *maxden = fps->framerate_max.den;
    *method = fps->vsync_method;
    return true;
}

bool vfg_out_sink_rate(uint64_t output, uint64_t *num, uint64_t *den)
{
    AVRational rate = av_buffersink_get_frame_rate(((OutputFilterPriv *)(uintptr_t)output)->ofilter.filter);
    *num = rate.num;
    *den = rate.den;
    return true;
}

bool vfg_out_rate_above(uint64_t num, uint64_t den, uint64_t maxnum, uint64_t maxden, uint64_t *above)
{
    *above = av_q2d((AVRational){ (int)num, (int)den }) > av_q2d((AVRational){ (int)maxnum, (int)maxden });
    return true;
}

bool vfg_out_rate_limits(uint64_t output, uint64_t *supported, uint64_t *clip)
{
    FPSConvContext *fps = &((OutputFilterPriv *)(uintptr_t)output)->fps;
    *supported = (uintptr_t)fps->framerate_supported;
    *clip = fps->framerate_clip;
    return true;
}

bool vfg_out_nearest_rate(uint64_t list, uint64_t num, uint64_t den, uint64_t *n, uint64_t *d)
{
    const AVRational *values = (const AVRational *)(uintptr_t)list;
    AVRational match = values[av_find_nearest_q_idx((AVRational){(int)num, (int)den}, values)];
    *n = match.num;
    *d = match.den;
    return true;
}

bool vfg_out_reduce(uint64_t num, uint64_t den, uint64_t clip, uint64_t *n, uint64_t *d)
{
    int rn, rd;
    av_reduce(&rn, &rd, (int)num, (int)den, (int)clip);
    *n = rn;
    *d = rd;
    return true;
}

bool vfg_out_store_rate(uint64_t output, uint64_t num, uint64_t den)
{
    ((OutputFilterPriv *)(uintptr_t)output)->fps.framerate = (AVRational){(int)num, (int)den};
    return true;
}

bool vfg_out_lock_timebase(uint64_t output, uint64_t num, uint64_t den)
{
    OutputFilterPriv *p = (OutputFilterPriv *)(uintptr_t)output;
    p->tb_out = (AVRational){(int)num, (int)den};
    p->tb_out_locked = 1;
    return true;
}

bool vfg_out_frame_pts(uint64_t frame, uint64_t *pts)
{
    *pts = ((AVFrame *)(uintptr_t)frame)->pts;
    return true;
}

bool vfg_out_log2(uint64_t word, uint64_t *bits)
{
    *bits = av_log2((unsigned)word);
    return true;
}

bool vfg_out_rescaled(uint64_t frame, uint64_t start, uint64_t num, uint64_t den, uint64_t *pts, uint64_t *offset)
{
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    AVRational tb = { (int)num, (int)den };
    *pts = av_rescale_q(f->pts, f->time_base, tb);
    *offset = av_rescale_q((int64_t)start, AV_TIME_BASE_Q, tb);
    return true;
}

bool vfg_out_store_pts(uint64_t frame, uint64_t pts, uint64_t num, uint64_t den)
{
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    f->pts = (int64_t)pts;
    f->time_base = (AVRational){(int)num,(int)den};
    return true;
}

bool vfg_out_debug(uint64_t *enabled)
{
    *enabled = debug_ts;
    return true;
}

bool vfg_out_debug_adjust(uint64_t logctx, uint64_t frame, uint64_t num, uint64_t den, uint64_t bits)
{
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    AVRational tb = { (int)num, (int)den };
    av_log((void *)(uintptr_t)logctx, AV_LOG_INFO, "filter -> pts:%s pts_time:%s exact:%f time_base:%d/%d\n",
           av_ts2str(f->pts), av_ts2timestr(f->pts, &tb), av_int2double(bits), tb.num, tb.den);
    return true;
}

bool vfg_out_less(uint64_t a, uint64_t b, uint64_t *yes)
{
    *yes = av_int2double(a) < av_int2double(b);
    return true;
}

bool vfg_out_less_equal(uint64_t a, uint64_t b, uint64_t *yes)
{
    *yes = av_int2double(a) <= av_int2double(b);
    return true;
}

bool vfg_out_not_equal(uint64_t a, uint64_t b, uint64_t *yes)
{
    *yes = av_int2double(a) != av_int2double(b);
    return true;
}

bool vfg_out_round64(uint64_t bits, uint64_t *value)
{
    *value = llrint(av_int2double(bits));
    return true;
}

bool vfg_out_round32(uint64_t bits, uint64_t *value)
{
    *value = llrintf((float)av_int2double(bits));
    return true;
}

bool vfg_out_history(uint64_t output, uint64_t *a, uint64_t *b, uint64_t *c)
{
    FPSConvContext *fps = &((OutputFilterPriv *)(uintptr_t)output)->fps;
    *a = fps->frames_prev_hist[0];
    *b = fps->frames_prev_hist[1];
    *c = fps->frames_prev_hist[2];
    return true;
}

bool vfg_out_median(uint64_t a, uint64_t b, uint64_t c, uint64_t *value)
{
    *value = median3((int64_t)a, (int64_t)b, (int64_t)c);
    return true;
}

bool vfg_out_duration_args(uint64_t output, uint64_t frame, uint64_t *duration, uint64_t *from, uint64_t *to)
{
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    *duration = f->duration;
    *from = av_double2int(av_q2d(f->time_base));
    *to = av_double2int(av_q2d(((OutputFilterPriv *)(uintptr_t)output)->tb_out));
    return true;
}

bool vfg_out_adjust(uint64_t output, uint64_t frame, uint64_t *bits)
{
    OutputFilterPriv *p = (OutputFilterPriv *)(uintptr_t)output;
    *bits = av_double2int(adjust_frame_pts_to_encoder_tb(p->ofilter.graph, (AVFrame *)(uintptr_t)frame, p->tb_out, p->ts_offset));
    return true;
}

bool vfg_out_sync_state(uint64_t output, uint64_t *pts, uint64_t *number, uint64_t *method)
{
    OutputFilterPriv *p = (OutputFilterPriv *)(uintptr_t)output;
    *pts = p->next_pts;
    *number = p->fps.frame_number;
    *method = p->fps.vsync_method;
    return true;
}

bool vfg_out_update_next(uint64_t output, uint64_t pts)
{
    ((OutputFilterPriv *)(uintptr_t)output)->next_pts = (int64_t)pts;
    return true;
}

bool vfg_out_set_duration(uint64_t frame, uint64_t duration)
{
    ((AVFrame *)(uintptr_t)frame)->duration = (int64_t)duration;
    return true;
}

bool vfg_out_drop_threshold(uint64_t *enabled, uint64_t *bits)
{
    *enabled = !!frame_drop_threshold;
    *bits = av_double2int((double)frame_drop_threshold);
    return true;
}

bool vfg_out_dup_excess(uint64_t count, uint64_t *above)
{
    *above = (int64_t)count > dts_error_threshold * 30;
    return true;
}

bool vfg_out_last_dropped(uint64_t output, uint64_t *dropped)
{
    *dropped = ((OutputFilterPriv *)(uintptr_t)output)->fps.last_dropped;
    return true;
}

bool vfg_out_count_drop(uint64_t output)
{
    atomic_fetch_add(&((OutputFilterPriv *)(uintptr_t)output)->ofilter.nb_frames_drop, 1);
    return true;
}

bool vfg_out_increment_last_drop(uint64_t output)
{
    ((OutputFilterPriv *)(uintptr_t)output)->fps.last_dropped++;
    return true;
}

bool vfg_out_shift_history(uint64_t output, uint64_t prev)
{
    FPSConvContext *fps = &((OutputFilterPriv *)(uintptr_t)output)->fps;
    memmove(fps->frames_prev_hist + 1, fps->frames_prev_hist,
            sizeof(fps->frames_prev_hist[0]) * (FF_ARRAY_ELEMS(fps->frames_prev_hist) - 1));
    fps->frames_prev_hist[0] = (int64_t)prev;
    return true;
}

bool vfg_out_count_dup(uint64_t output, uint64_t count, uint64_t *old, uint64_t *warning)
{
    OutputFilterPriv *p = (OutputFilterPriv *)(uintptr_t)output;
    *old = atomic_fetch_add(&p->ofilter.nb_frames_dup, count);
    *warning = p->fps.dup_warning;
    return true;
}

bool vfg_out_raise_warning(uint64_t output)
{
    ((OutputFilterPriv *)(uintptr_t)output)->fps.dup_warning *= 10;
    return true;
}

bool vfg_out_remember_drop(uint64_t output, uint64_t value)
{
    ((OutputFilterPriv *)(uintptr_t)output)->fps.last_dropped = value;
    return true;
}

bool vfg_out_key(uint64_t frame, uint64_t *has)
{
    *has = !!(((AVFrame *)(uintptr_t)frame)->flags & AV_FRAME_FLAG_KEY);
    return true;
}

bool vfg_out_mark_dropped_key(uint64_t output)
{
    ((OutputFilterPriv *)(uintptr_t)output)->fps.dropped_keyframe |= 1;
    return true;
}

bool vfg_out_require(uint64_t ok)
{
    av_assert0(ok);
    return true;
}

bool vfg_out_sync_log(uint64_t output, uint64_t event, uint64_t value)
{
    OutputFilterPriv *p = (OutputFilterPriv *)(uintptr_t)output;
    switch (event) {
    case 0: av_log(p, AV_LOG_VERBOSE, "Past duration %f too large\n", -av_int2double(value)); break;
    case 1: av_log(p, AV_LOG_DEBUG, "Clipping frame in rate conversion by %f\n", -av_int2double(value)); break;
    case 2: av_log(p, AV_LOG_DEBUG, "Not duplicating %d initial frames\n", (int)lrintf((float)av_int2double(value))); break;
    case 3: av_log(p, AV_LOG_VERBOSE, "*** dropping frame %"PRId64" at ts %"PRId64"\n", p->fps.frame_number, p->fps.last_frame->pts); break;
    case 4: av_log(p, AV_LOG_ERROR, "%"PRId64" frame duplication too large, skipping\n", (int64_t)value); break;
    case 5: av_log(p, AV_LOG_VERBOSE, "*** %"PRId64" dup!\n", (int64_t)value); break;
    case 6: av_log(p, AV_LOG_WARNING, "More than %"PRIu64" frames duplicated\n", value); break;
    }
    return true;
}

bool vfg_out_message(uint64_t output, uint64_t event, uint64_t code)
{
    OutputFilterPriv *p = (OutputFilterPriv *)(uintptr_t)output;
    switch (event) {
    case 0: av_log(p, AV_LOG_ERROR, "Demuxing timebase not available - cannot use it for encoding\n"); break;
    case 1: av_log(p, AV_LOG_WARNING, "No information about the input framerate is available. Falling back to a default value of 25fps. Use the -r option if you want a different framerate.\n"); break;
    case 2: av_log(p, AV_LOG_WARNING, "No filtered frames for output stream, trying to initialize anyway.\n"); break;
    case 3: av_log(p, AV_LOG_WARNING, "Error in retrieving a frame from the filtergraph: %s\n", av_err2str((int)code)); break;
    case 4: av_log(p, AV_LOG_ERROR, "Could not choose an output time base\n"); break;
    }
    return true;
}

bool vfg_out_got_frame(uint64_t thread, uint64_t *got)
{
    *got = ((FilterGraphThread *)(uintptr_t)thread)->got_frame;
    return true;
}

bool vfg_out_dummy(uint64_t output, uint64_t thread, uint64_t *frame, uint64_t *channels)
{
    OutputFilterPriv *p = (OutputFilterPriv *)(uintptr_t)output;
    AVFrame *f = ((FilterGraphThread *)(uintptr_t)thread)->frame;
    f->time_base = p->tb_out;
    f->format = p->format;
    f->width = p->width;
    f->height = p->height;
    f->sample_aspect_ratio = p->sample_aspect_ratio;
    f->sample_rate = p->sample_rate;
    *frame = (uintptr_t)f;
    *channels = p->ch_layout.nb_channels;
    return true;
}

bool vfg_out_copy_channels(uint64_t output, uint64_t frame, uint64_t *code)
{
    *code = av_channel_layout_copy(&((AVFrame *)(uintptr_t)frame)->ch_layout,
                                   &((OutputFilterPriv *)(uintptr_t)output)->ch_layout);
    return true;
}

bool vfg_out_data(uint64_t frame, uint64_t *data)
{
    *data = (uintptr_t)frame_data((AVFrame *)(uintptr_t)frame);
    return true;
}

bool vfg_out_clear_side(uint64_t data)
{
    FrameData *fd = (FrameData *)(uintptr_t)data;
    av_frame_side_data_free(&fd->side_data, &fd->nb_side_data);
    return true;
}

bool vfg_out_copy_side(uint64_t output, uint64_t data, uint64_t *code)
{
    OutputFilterPriv *p = (OutputFilterPriv *)(uintptr_t)output;
    FrameData *fd = (FrameData *)(uintptr_t)data;
    *code = clone_side_data(&fd->side_data, &fd->nb_side_data, p->side_data, p->nb_side_data, 0);
    return true;
}

bool vfg_out_stamp_rate(uint64_t output, uint64_t data)
{
    ((FrameData *)(uintptr_t)data)->frame_rate_filter = ((OutputFilterPriv *)(uintptr_t)output)->fps.framerate;
    return true;
}

bool vfg_out_has_buffer(uint64_t frame, uint64_t *yes)
{
    *yes = !!((AVFrame *)(uintptr_t)frame)->buf[0];
    return true;
}

bool vfg_out_send(uint64_t output, uint64_t frame, uint64_t *code)
{
    OutputFilterPriv *p = (OutputFilterPriv *)(uintptr_t)output;
    FilterGraphPriv *g = fgp_from_fg(p->ofilter.graph);
    *code = sch_filter_send(g->sch, g->sch_idx, p->ofilter.index, (AVFrame *)(uintptr_t)frame);
    return true;
}

bool vfg_out_unref(uint64_t frame)
{
    av_frame_unref((AVFrame *)(uintptr_t)frame);
    return true;
}

bool vfg_out_ended(uint64_t output, uint64_t thread, uint64_t *closed)
{
    *closed = ((FilterGraphThread *)(uintptr_t)thread)->eof_out[((OutputFilterPriv *)(uintptr_t)output)->ofilter.index];
    return true;
}

bool vfg_out_mark_end(uint64_t output, uint64_t thread)
{
    ((FilterGraphThread *)(uintptr_t)thread)->eof_out[((OutputFilterPriv *)(uintptr_t)output)->ofilter.index] = 1;
    return true;
}

bool vfg_out_count_done(uint64_t output)
{
    fgp_from_fg(((OutputFilterPriv *)(uintptr_t)output)->ofilter.graph)->nb_outputs_done++;
    return true;
}

bool vfg_out_output_type(uint64_t output, uint64_t *type)
{
    *type = ((OutputFilterPriv *)(uintptr_t)output)->ofilter.type;
    return true;
}

bool vfg_out_last_frame(uint64_t output, uint64_t *frame)
{
    *frame = (uintptr_t)((OutputFilterPriv *)(uintptr_t)output)->fps.last_frame;
    return true;
}

bool vfg_out_sync(uint64_t output, uint64_t frame, uint64_t *count, uint64_t *prev)
{
    int64_t n = !!frame, p = 0;
    video_sync_process((OutputFilterPriv *)(uintptr_t)output, (AVFrame *)(uintptr_t)frame, &n, &p);
    *count = n;
    *prev = p;
    return true;
}

bool vfg_out_ref(uint64_t output, uint64_t src, uint64_t *code, uint64_t *frame)
{
    OutputFilterPriv *p = (OutputFilterPriv *)(uintptr_t)output;
    AVFrame *f = fgp_from_fg(p->ofilter.graph)->frame_enc;
    *code = av_frame_ref(f, (AVFrame *)(uintptr_t)src);
    *frame = (uintptr_t)f;
    return true;
}

bool vfg_out_video_pts(uint64_t output, uint64_t frame, uint64_t *dropped_key)
{
    OutputFilterPriv *p = (OutputFilterPriv *)(uintptr_t)output;
    ((AVFrame *)(uintptr_t)frame)->pts = p->next_pts;
    *dropped_key = p->fps.dropped_keyframe;
    return true;
}

bool vfg_out_recover_key(uint64_t output, uint64_t frame)
{
    ((AVFrame *)(uintptr_t)frame)->flags |= AV_FRAME_FLAG_KEY;
    ((OutputFilterPriv *)(uintptr_t)output)->fps.dropped_keyframe = 0;
    return true;
}

bool vfg_out_audio_next(uint64_t output, uint64_t *pts)
{
    *pts = ((OutputFilterPriv *)(uintptr_t)output)->next_pts;
    return true;
}

bool vfg_out_audio_rescale(uint64_t output, uint64_t frame, uint64_t *pts, uint64_t *offset)
{
    OutputFilterPriv *p = (OutputFilterPriv *)(uintptr_t)output;
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    *pts = av_rescale_q(f->pts, f->time_base, p->tb_out);
    *offset = av_rescale_q(p->ts_offset, AV_TIME_BASE_Q, p->tb_out);
    return true;
}

bool vfg_out_audio_timing(uint64_t output, uint64_t frame, uint64_t pts)
{
    OutputFilterPriv *p = (OutputFilterPriv *)(uintptr_t)output;
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    f->pts = (int64_t)pts;
    f->time_base = p->tb_out;
    f->duration = av_rescale_q(f->nb_samples, (AVRational){1, f->sample_rate}, p->tb_out);
    p->next_pts = f->pts + f->duration;
    return true;
}

bool vfg_out_advance(uint64_t output)
{
    OutputFilterPriv *p = (OutputFilterPriv *)(uintptr_t)output;
    p->fps.frame_number++;
    p->next_pts++;
    return true;
}

bool vfg_out_clear_key(uint64_t frame)
{
    ((AVFrame *)(uintptr_t)frame)->flags &= ~AV_FRAME_FLAG_KEY;
    return true;
}

bool vfg_out_mark_frame(uint64_t thread)
{
    ((FilterGraphThread *)(uintptr_t)thread)->got_frame = 1;
    return true;
}

bool vfg_out_move(uint64_t prev, uint64_t frame)
{
    av_frame_move_ref((AVFrame *)(uintptr_t)prev, (AVFrame *)(uintptr_t)frame);
    return true;
}

bool vfg_out_close(uint64_t output, uint64_t thread, uint64_t *code)
{
    *code = close_output((OutputFilterPriv *)(uintptr_t)output, (FilterGraphThread *)(uintptr_t)thread);
    return true;
}

bool vfg_out_pull(uint64_t output, uint64_t frame, uint64_t *code)
{
    *code = av_buffersink_get_frame_flags(((OutputFilterPriv *)(uintptr_t)output)->ofilter.filter, (AVFrame *)(uintptr_t)frame,
                                          AV_BUFFERSINK_FLAG_NO_REQUEST);
    return true;
}

bool vfg_out_emit(uint64_t output, uint64_t thread, uint64_t frame, uint64_t *code)
{
    *code = fg_output_frame((OutputFilterPriv *)(uintptr_t)output, (FilterGraphThread *)(uintptr_t)thread, (AVFrame *)(uintptr_t)frame);
    return true;
}

bool vfg_out_sink_timebase(uint64_t output, uint64_t frame)
{
    ((AVFrame *)(uintptr_t)frame)->time_base =
        av_buffersink_get_time_base(((OutputFilterPriv *)(uintptr_t)output)->ofilter.filter);
    return true;
}

bool vfg_out_debug_raw(uint64_t output, uint64_t frame)
{
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    av_log((void *)(uintptr_t)output, AV_LOG_INFO, "filter_raw -> pts:%s pts_time:%s time_base:%d/%d\n",
           av_ts2str(f->pts), av_ts2timestr(f->pts, &f->time_base), f->time_base.num, f->time_base.den);
    return true;
}

bool vfg_out_locked(uint64_t output, uint64_t *value)
{
    *value = ((OutputFilterPriv *)(uintptr_t)output)->tb_out_locked;
    return true;
}

bool vfg_out_choose(uint64_t output, uint64_t frame, uint64_t *code)
{
    *code = choose_out_timebase((OutputFilterPriv *)(uintptr_t)output, (AVFrame *)(uintptr_t)frame);
    return true;
}

bool vfg_out_post(uint64_t data)
{
    ((FrameData *)(uintptr_t)data)->wallclock[LATENCY_PROBE_FILTER_POST] = av_gettime_relative();
    return true;
}

bool vfg_out_meta(uint64_t output, uint64_t *value)
{
    *value = fgp_from_fg(((OutputFilterPriv *)(uintptr_t)output)->ofilter.graph)->is_meta;
    return true;
}

bool vfg_out_clear_bits(uint64_t data)
{
    ((FrameData *)(uintptr_t)data)->bits_per_raw_sample = 0;
    return true;
}

bool vfg_out_duration(uint64_t frame, uint64_t *value)
{
    *value = ((AVFrame *)(uintptr_t)frame)->duration;
    return true;
}

bool vfg_out_sink_duration(uint64_t frame, uint64_t n, uint64_t d)
{
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    f->duration = av_rescale_q(1, (AVRational){(int)d, (int)n}, f->time_base);
    return true;
}
