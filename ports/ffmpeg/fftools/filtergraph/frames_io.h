/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native FFmpeg object and library operations for the checked filter graph. */

bool vfg_fr_counts(uint64_t fg, uint64_t *inputs, uint64_t *outputs)
{
    FilterGraph *g = (FilterGraph *)(uintptr_t)fg;
    *inputs = g->nb_inputs;
    *outputs = g->nb_outputs;
    return true;
}

bool vfg_fr_input(uint64_t fg, uint64_t i, uint64_t *input)
{
    *input = (uintptr_t)((FilterGraph *)(uintptr_t)fg)->inputs[i];
    return true;
}

bool vfg_fr_input_format(uint64_t input, uint64_t *format)
{
    *format = ifp_from_ifilter((InputFilter *)(uintptr_t)input)->format;
    return true;
}

bool vfg_fr_eof_in(uint64_t thread, uint64_t i, uint64_t *eof)
{
    *eof = ((FilterGraphThread *)(uintptr_t)thread)->eof_in[i];
    return true;
}

bool vfg_fr_eof_out(uint64_t thread, uint64_t i, uint64_t *eof)
{
    *eof = ((FilterGraphThread *)(uintptr_t)thread)->eof_out[i];
    return true;
}

bool vfg_fr_failed_requests(uint64_t input, uint64_t *requests)
{
    *requests = (int)av_buffersrc_get_nb_failed_requests(((InputFilter *)(uintptr_t)input)->filter);
    return true;
}

bool vfg_fr_require(uint64_t condition)
{
    av_assert0(condition);
    return true;
}

bool vfg_fr_graph(uint64_t thread, uint64_t *graph)
{
    *graph = (uintptr_t)((FilterGraphThread *)(uintptr_t)thread)->graph;
    return true;
}

bool vfg_fr_next(uint64_t thread, uint64_t i)
{
    ((FilterGraphThread *)(uintptr_t)thread)->next_in = i;
    return true;
}

bool vfg_fr_outputs_done(uint64_t fg, uint64_t *done)
{
    *done = fgp_from_fg((FilterGraph *)(uintptr_t)fg)->nb_outputs_done;
    return true;
}

bool vfg_fr_have_sources(uint64_t fg, uint64_t *sources)
{
    *sources = fgp_from_fg((FilterGraph *)(uintptr_t)fg)->have_sources;
    return true;
}

bool vfg_fr_output_step(uint64_t fg, uint64_t i, uint64_t thread, uint64_t frame, uint64_t *code)
{
    OutputFilterPriv *ofp = ofp_from_ofilter(((FilterGraph *)(uintptr_t)fg)->outputs[i]);
    *code = fg_output_step(ofp, (FilterGraphThread *)(uintptr_t)thread, (AVFrame *)(uintptr_t)frame);
    return true;
}

bool vfg_fr_oldest(uint64_t graph, uint64_t *code)
{
    *code = avfilter_graph_request_oldest((AVFilterGraph *)(uintptr_t)graph);
    return true;
}

bool vfg_fr_choose(uint64_t fg, uint64_t thread, uint64_t *index)
{
    *index = choose_input((FilterGraph *)(uintptr_t)fg, (FilterGraphThread *)(uintptr_t)thread);
    return true;
}

bool vfg_fr_input_eof(uint64_t input, uint64_t *ended)
{
    *ended = ((InputFilterPriv *)(uintptr_t)input)->eof;
    return true;
}

bool vfg_fr_finish_input(uint64_t input)
{
    InputFilterPriv *p = (InputFilterPriv *)(uintptr_t)input;
    FilterGraphPriv *g = fgp_from_fg(p->ifilter.graph);
    sch_filter_receive_finish(g->sch, g->sch_idx, p->ifilter.index);
    p->eof = 1;
    return true;
}

bool vfg_fr_media(uint64_t input, uint64_t *type, uint64_t *flags)
{
    InputFilterPriv *p = ifp_from_ifilter((InputFilter *)(uintptr_t)input);
    *type = p->ifilter.type;
    *flags = p->opts.flags;
    return true;
}

bool vfg_fr_replace_hw(uint64_t input, uint64_t frame, uint64_t *code)
{
    InputFilterPriv *p = ifp_from_ifilter((InputFilter *)(uintptr_t)input);
    *code = av_buffer_replace(&p->hw_frames_ctx, ((AVFrame *)(uintptr_t)frame)->hw_frames_ctx);
    return true;
}

bool vfg_fr_set_timebase(uint64_t input, uint64_t frame, uint64_t kind)
{
    InputFilterPriv *p = ifp_from_ifilter((InputFilter *)(uintptr_t)input);
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    switch (kind) {
    case 1: p->time_base = (AVRational){1, f->sample_rate}; break;
    case 2: p->time_base = av_inv_q(p->opts.framerate); break;
    default: p->time_base = f->time_base;
    }
    return true;
}

bool vfg_fr_copy_fields(uint64_t input, uint64_t frame, uint64_t *code)
{
    InputFilterPriv *p = ifp_from_ifilter((InputFilter *)(uintptr_t)input);
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    p->format = f->format;
    p->width = f->width;
    p->height = f->height;
    p->sample_aspect_ratio = f->sample_aspect_ratio;
    p->color_space = f->colorspace;
    p->color_range = f->color_range;
    p->alpha_mode = f->alpha_mode;
    p->sample_rate = f->sample_rate;
    *code = av_channel_layout_copy(&p->ch_layout, &f->ch_layout);
    return true;
}

bool vfg_fr_clear_side(uint64_t input)
{
    InputFilterPriv *p = ifp_from_ifilter((InputFilter *)(uintptr_t)input);
    av_frame_side_data_free(&p->side_data, &p->nb_side_data);
    return true;
}

bool vfg_fr_frame_side_count(uint64_t frame, uint64_t *count)
{
    *count = ((AVFrame *)(uintptr_t)frame)->nb_side_data;
    return true;
}

bool vfg_fr_frame_side(uint64_t frame, uint64_t i, uint64_t *sd, uint64_t *global, uint64_t *matrix)
{
    AVFrameSideData *d = ((AVFrame *)(uintptr_t)frame)->side_data[i];
    *sd = (uintptr_t)d;
    *global = !!(av_frame_side_data_desc(d->type)->props & AV_SIDE_DATA_PROP_GLOBAL);
    *matrix = d->type == AV_FRAME_DATA_DISPLAYMATRIX;
    return true;
}

bool vfg_fr_clone_side(uint64_t input, uint64_t sd, uint64_t replace, uint64_t *code)
{
    InputFilterPriv *p = ifp_from_ifilter((InputFilter *)(uintptr_t)input);
    *code = av_frame_side_data_clone(&p->side_data, &p->nb_side_data, (AVFrameSideData *)(uintptr_t)sd,
                                     replace ? AV_FRAME_SIDE_DATA_FLAG_REPLACE : 0);
    return true;
}

bool vfg_fr_side(uint64_t frame, uint64_t kind, uint64_t *sd)
{
    *sd = (uintptr_t)av_frame_get_side_data((AVFrame *)(uintptr_t)frame,
            kind ? AV_FRAME_DATA_DOWNMIX_INFO : AV_FRAME_DATA_DISPLAYMATRIX);
    return true;
}

bool vfg_fr_side_present(uint64_t input, uint64_t kind, uint64_t *present)
{
    InputFilterPriv *p = ifp_from_ifilter((InputFilter *)(uintptr_t)input);
    *present = kind ? p->downmixinfo_present : p->displaymatrix_present;
    return true;
}

bool vfg_fr_side_differs(uint64_t input, uint64_t kind, uint64_t sd, uint64_t *differs)
{
    InputFilterPriv *p = ifp_from_ifilter((InputFilter *)(uintptr_t)input);
    const uint8_t *data = ((AVFrameSideData *)(uintptr_t)sd)->data;
    *differs = kind ? !!memcmp(data, &p->downmixinfo, sizeof(p->downmixinfo)) :
                      !!memcmp(data, p->displaymatrix, sizeof(p->displaymatrix));
    return true;
}

bool vfg_fr_copy_side(uint64_t input, uint64_t kind, uint64_t sd)
{
    InputFilterPriv *p = ifp_from_ifilter((InputFilter *)(uintptr_t)input);
    const uint8_t *data = ((AVFrameSideData *)(uintptr_t)sd)->data;
    if (kind) memcpy(&p->downmixinfo, data, sizeof(p->downmixinfo));
    else      memcpy(p->displaymatrix, data, sizeof(p->displaymatrix));
    return true;
}

bool vfg_fr_set_present(uint64_t input, uint64_t kind, uint64_t present)
{
    InputFilterPriv *p = ifp_from_ifilter((InputFilter *)(uintptr_t)input);
    if (kind) p->downmixinfo_present = !!present;
    else      p->displaymatrix_present = !!present;
    return true;
}

bool vfg_fr_rates(uint64_t input, uint64_t upstream, uint64_t *current, uint64_t *num, uint64_t *den)
{
    InputFilterPriv *p = ifp_from_ifilter((InputFilter *)(uintptr_t)input);
    OutputFilterPriv *out = ofp_from_ofilter((OutputFilter *)(uintptr_t)upstream);
    *current = p->opts.framerate.num;
    *num = out->fps.framerate.num;
    *den = out->fps.framerate.den;
    return true;
}

bool vfg_fr_set_rate(uint64_t input, uint64_t num, uint64_t den)
{
    ifp_from_ifilter((InputFilter *)(uintptr_t)input)->opts.framerate =
        (AVRational){ (int)num, (int)den };
    return true;
}

bool vfg_fr_set_cfr(uint64_t input)
{
    ifp_from_ifilter((InputFilter *)(uintptr_t)input)->opts.flags |= IFILTER_FLAG_CFR;
    return true;
}

bool vfg_fr_output_side_count(uint64_t upstream, uint64_t *count)
{
    *count = ofp_from_ofilter((OutputFilter *)(uintptr_t)upstream)->nb_side_data;
    return true;
}

bool vfg_fr_output_side(uint64_t upstream, uint64_t i, uint64_t *sd)
{
    *sd = (uintptr_t)ofp_from_ofilter((OutputFilter *)(uintptr_t)upstream)->side_data[i];
    return true;
}

bool vfg_fr_input_context(uint64_t input, uint64_t *fg, uint64_t *index, uint64_t *filter)
{
    InputFilter *f = (InputFilter *)(uintptr_t)input;
    *fg = (uintptr_t)f->graph;
    *index = f->index;
    *filter = (uintptr_t)f->filter;
    return true;
}

bool vfg_fr_mark_eof(uint64_t thread, uint64_t i)
{
    ((FilterGraphThread *)(uintptr_t)thread)->eof_in[i] = 1;
    return true;
}

bool vfg_fr_close_source(uint64_t input, uint64_t pts, uint64_t num, uint64_t den, uint64_t *code)
{
    InputFilterPriv *p = ifp_from_ifilter((InputFilter *)(uintptr_t)input);
    int64_t end = av_rescale_q_rnd((int64_t)pts, (AVRational){(int)num,(int)den}, p->time_base,
                                   AV_ROUND_NEAR_INF | AV_ROUND_PASS_MINMAX);
    *code = av_buffersrc_close(p->ifilter.filter, end, AV_BUFFERSRC_FLAG_PUSH);
    return true;
}

bool vfg_fr_fallback(uint64_t input, uint64_t *frame)
{
    *frame = (uintptr_t)ifp_from_ifilter((InputFilter *)(uintptr_t)input)->opts.fallback;
    return true;
}

bool vfg_fr_fallback_side(uint64_t input, uint64_t frame, uint64_t *code)
{
    InputFilterPriv *p = ifp_from_ifilter((InputFilter *)(uintptr_t)input);
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    *code = clone_side_data(&p->side_data, &p->nb_side_data, f->side_data, f->nb_side_data, 0);
    return true;
}

bool vfg_fr_all_formats(uint64_t fg, uint64_t *ready)
{
    *ready = ifilter_has_all_input_formats((FilterGraph *)(uintptr_t)fg);
    return true;
}

bool vfg_fr_configure(uint64_t fg, uint64_t thread, uint64_t *code)
{
    *code = configure_filtergraph((FilterGraph *)(uintptr_t)fg, (FilterGraphThread *)(uintptr_t)thread);
    return true;
}

bool vfg_fr_compare_audio(uint64_t input, uint64_t frame, uint64_t *format, uint64_t *rate)
{
    InputFilterPriv *p = ifp_from_ifilter((InputFilter *)(uintptr_t)input);
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    *format = p->format == f->format;
    *rate = p->sample_rate == f->sample_rate;
    return true;
}

bool vfg_fr_layout_equal(uint64_t input, uint64_t frame, uint64_t *equal)
{
    InputFilterPriv *p = ifp_from_ifilter((InputFilter *)(uintptr_t)input);
    *equal = !av_channel_layout_compare(&p->ch_layout, &((AVFrame *)(uintptr_t)frame)->ch_layout);
    return true;
}

bool vfg_fr_compare_video(uint64_t input, uint64_t frame, uint64_t *format, uint64_t *width, uint64_t *height, uint64_t *space, uint64_t *range, uint64_t *alpha)
{
    InputFilterPriv *p = ifp_from_ifilter((InputFilter *)(uintptr_t)input);
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    *format = p->format == f->format;
    *width = p->width == f->width;
    *height = p->height == f->height;
    *space = p->color_space == f->colorspace;
    *range = p->color_range == f->color_range;
    *alpha = p->alpha_mode == f->alpha_mode;
    return true;
}

bool vfg_fr_hw_frames(uint64_t input, uint64_t frame, uint64_t *old_ref, uint64_t *new_ref, uint64_t *old_data, uint64_t *new_data)
{
    InputFilterPriv *p = ifp_from_ifilter((InputFilter *)(uintptr_t)input);
    AVBufferRef *old = p->hw_frames_ctx, *now = ((AVFrame *)(uintptr_t)frame)->hw_frames_ctx;
    *old_ref = !!old;
    *new_ref = !!now;
    *old_data = old ? (uintptr_t)old->data : 0;
    *new_data = now ? (uintptr_t)now->data : 0;
    return true;
}

bool vfg_fr_drop(uint64_t fg, uint64_t input, uint64_t frame)
{
    InputFilterPriv *p = ifp_from_ifilter((InputFilter *)(uintptr_t)input);
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    p->nb_dropped++;
    av_log_once((FilterGraph *)(uintptr_t)fg, AV_LOG_WARNING, AV_LOG_DEBUG, &p->drop_warned,
                "Avoiding reinit; dropping frame pts: %s bound for %s\n", av_ts2str(f->pts), p->ifilter.name);
    return true;
}

bool vfg_fr_parameters(uint64_t input, uint64_t frame, uint64_t *code)
{
    *code = ifilter_parameters_from_frame((InputFilter *)(uintptr_t)input, (AVFrame *)(uintptr_t)frame);
    return true;
}

bool vfg_fr_upstream(uint64_t input, uint64_t *output)
{
    *output = (uintptr_t)ifp_from_ifilter((InputFilter *)(uintptr_t)input)->ofilter_src;
    return true;
}

bool vfg_fr_output_parameters(uint64_t input, uint64_t output, uint64_t *code)
{
    *code = ifilter_parameters_from_ofilter((InputFilter *)(uintptr_t)input, (OutputFilter *)(uintptr_t)output);
    return true;
}

bool vfg_fr_allocate(uint64_t *frame)
{
    *frame = (uintptr_t)av_frame_alloc();
    return true;
}

bool vfg_fr_move(uint64_t dst, uint64_t src)
{
    av_frame_move_ref((AVFrame *)(uintptr_t)dst, (AVFrame *)(uintptr_t)src);
    return true;
}

bool vfg_fr_queue_input(uint64_t input, uint64_t frame, uint64_t *code)
{
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    *code = av_fifo_write(ifp_from_ifilter((InputFilter *)(uintptr_t)input)->frame_queue, &f, 1);
    return true;
}

bool vfg_fr_free(uint64_t frame)
{
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    av_frame_free(&f);
    return true;
}

bool vfg_fr_unref(uint64_t frame)
{
    av_frame_unref((AVFrame *)(uintptr_t)frame);
    return true;
}

bool vfg_fr_read(uint64_t fg, uint64_t thread, uint64_t frame, uint64_t *code)
{
    *code = read_frames((FilterGraph *)(uintptr_t)fg, (FilterGraphThread *)(uintptr_t)thread, (AVFrame *)(uintptr_t)frame);
    return true;
}

bool vfg_fr_choke(uint64_t fg)
{
    FilterGraphPriv *p = fgp_from_fg((FilterGraph *)(uintptr_t)fg);
    sch_filter_choke_inputs(p->sch, p->sch_idx);
    return true;
}

bool vfg_fr_change_log(uint64_t graph, uint64_t frame_handle, uint64_t changes)
{
    FilterGraph *fg = (FilterGraph *)(uintptr_t)graph;
    AVFrame *frame = (AVFrame *)(uintptr_t)frame_handle;
    int need_reinit = changes;
    AVBPrint reason;
    av_bprint_init(&reason, 0, AV_BPRINT_SIZE_AUTOMATIC);
    if (need_reinit & AUDIO_CHANGED) {
        const char *sample_format_name = av_get_sample_fmt_name(frame->format);
        av_bprintf(&reason, "audio parameters changed to %d Hz, ", frame->sample_rate);
        av_channel_layout_describe_bprint(&frame->ch_layout, &reason);
        av_bprintf(&reason, ", %s, ", unknown_if_null(sample_format_name));
    }
    if (need_reinit & VIDEO_CHANGED) {
        const char *pixel_format_name = av_get_pix_fmt_name(frame->format);
        const char *color_space_name = av_color_space_name(frame->colorspace);
        const char *color_range_name = av_color_range_name(frame->color_range);
        const char *alpha_mode = av_alpha_mode_name(frame->alpha_mode);
        av_bprintf(&reason, "video parameters changed to %s(%s, %s), %dx%d, %s alpha,",
                unknown_if_null(pixel_format_name), unknown_if_null(color_range_name),
                unknown_if_null(color_space_name), frame->width, frame->height,
                unknown_if_null(alpha_mode));
    }
    if (need_reinit & MATRIX_CHANGED)
        av_bprintf(&reason, "display matrix changed, ");
    if (need_reinit & DOWNMIX_CHANGED)
        av_bprintf(&reason, "downmix medatata changed, ");
    if (need_reinit & HWACCEL_CHANGED)
        av_bprintf(&reason, "hwaccel changed, ");
    if (reason.len > 1)
        reason.str[reason.len - 2] = '\0'; // remove last comma
    av_log(fg, AV_LOG_INFO, "Reconfiguring filter graph%s%s\n", reason.len ? " because " : "", reason.str);
    return true;
}

bool vfg_fr_rescale(uint64_t input, uint64_t frame, uint64_t *matrix)
{
    InputFilterPriv *p = ifp_from_ifilter((InputFilter *)(uintptr_t)input);
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    f->pts = av_rescale_q(f->pts, f->time_base, p->time_base);
    f->duration = av_rescale_q(f->duration, f->time_base, p->time_base);
    f->time_base = p->time_base;
    *matrix = p->displaymatrix_applied;
    return true;
}

bool vfg_fr_remove_matrix(uint64_t frame)
{
    av_frame_remove_side_data((AVFrame *)(uintptr_t)frame, AV_FRAME_DATA_DISPLAYMATRIX);
    return true;
}

bool vfg_fr_data(uint64_t frame, uint64_t *data)
{
    *data = (uintptr_t)frame_data((AVFrame *)(uintptr_t)frame);
    return true;
}

bool vfg_fr_stamp_pre(uint64_t data)
{
    ((FrameData *)(uintptr_t)data)->wallclock[LATENCY_PROBE_FILTER_PRE] = av_gettime_relative();
    return true;
}

bool vfg_fr_push(uint64_t input, uint64_t frame, uint64_t *code)
{
    *code = av_buffersrc_add_frame_flags(((InputFilter *)(uintptr_t)input)->filter,
                                        (AVFrame *)(uintptr_t)frame, AV_BUFFERSRC_FLAG_PUSH);
    return true;
}

bool vfg_fr_message(uint64_t fg, uint64_t input, uint64_t event, uint64_t detail)
{
    FilterGraph *g = (FilterGraph *)(uintptr_t)fg;
    InputFilterPriv *p = (InputFilterPriv *)(uintptr_t)input;
    int code = (int)detail;
    switch (event) {
    case 0: av_log(g, AV_LOG_VERBOSE, "Filtergraph returned EOF, finishing\n"); break;
    case 1: av_log(g, AV_LOG_ERROR, "Error requesting a frame from the filtergraph: %s\n", av_err2str(code)); break;
    case 2: av_log(g, AV_LOG_ERROR, "Error initializing filters!\n"); break;
    case 3: av_log(g, AV_LOG_ERROR, "Cannot determine format of input %s after EOF\n", p->opts.name); break;
    case 4: av_log(g, AV_LOG_ERROR, "Error reinitializing filters!\n"); break;
    case 5: av_log(g, AV_LOG_ERROR, "Error while filtering: %s\n", av_err2str(code)); break;
    case 6: av_log(g, AV_LOG_ERROR, "Error configuring filter graph: %s\n", av_err2str(code)); break;
    case 7: av_log(g, AV_LOG_VERBOSE, "Filtering thread received EOF\n"); break;
    case 8: av_log(g, AV_LOG_VERBOSE, "Input %u no longer accepts new data\n", (unsigned)detail); break;
    case 9: av_log(g, AV_LOG_VERBOSE, "All consumers returned EOF\n"); break;
    case 10: av_log(g, AV_LOG_INFO, "Total changed input frames dropped : %"PRId64"\n", p->nb_dropped); break;
    case 11: av_log(g, AV_LOG_ERROR, "Error sending frames to consumers: %s\n", av_err2str(code)); break;
    }
    return true;
}

bool vfg_fr_thread_zero(uint64_t thread)
{
    memset((FilterGraphThread *)(uintptr_t)thread, 0, sizeof(FilterGraphThread));
    return true;
}

bool vfg_fr_thread_alloc(uint64_t thread, uint64_t fg, uint64_t kind, uint64_t *allocated)
{
    FilterGraphThread *t = (FilterGraphThread *)(uintptr_t)thread;
    FilterGraph *g = (FilterGraph *)(uintptr_t)fg;
    switch (kind) {
    case 0: *allocated = (uintptr_t)(t->frame = av_frame_alloc()); break;
    case 1: *allocated = (uintptr_t)(t->eof_in = av_calloc(g->nb_inputs, sizeof(*t->eof_in))); break;
    case 2: *allocated = (uintptr_t)(t->eof_out = av_calloc(g->nb_outputs, sizeof(*t->eof_out))); break;
    default: *allocated = (uintptr_t)(t->frame_queue_out = av_fifo_alloc2(1, sizeof(AVFrame *), AV_FIFO_FLAG_AUTO_GROW));
    }
    return true;
}

bool vfg_fr_thread_queue(uint64_t thread, uint64_t *fifo)
{
    *fifo = (uintptr_t)((FilterGraphThread *)(uintptr_t)thread)->frame_queue_out;
    return true;
}

bool vfg_fr_fifo_read(uint64_t fifo, uint64_t *code, uint64_t *frame)
{
    AVFrame *f = NULL;
    *code = av_fifo_read((AVFifo *)(uintptr_t)fifo, &f, 1);
    *frame = (uintptr_t)f;
    return true;
}

bool vfg_fr_fifo_free(uint64_t thread)
{
    av_fifo_freep2(&((FilterGraphThread *)(uintptr_t)thread)->frame_queue_out);
    return true;
}

bool vfg_fr_thread_free(uint64_t thread)
{
    FilterGraphThread *t = (FilterGraphThread *)(uintptr_t)thread;
    av_frame_free(&t->frame);
    av_freep(&t->eof_in);
    av_freep(&t->eof_out);
    avfilter_graph_free(&t->graph);
    return true;
}

bool vfg_fr_thread_uninit(uint64_t thread)
{
    fg_thread_uninit((FilterGraphThread *)(uintptr_t)thread);
    return true;
}

bool vfg_fr_thread_init(uint64_t thread, uint64_t fg, uint64_t *code)
{
    *code = fg_thread_init((FilterGraphThread *)(uintptr_t)thread, (FilterGraph *)(uintptr_t)fg);
    return true;
}

bool vfg_fr_simple_name(uint64_t fg)
{
    FilterGraph *g = (FilterGraph *)(uintptr_t)fg;
    OutputFilter *out = g->outputs[0];
    char name[16];
    snprintf(name, sizeof(name), "%cf%s", av_get_media_type_string(out->type)[0], out->output_name);
    ff_thread_setname(name);
    return true;
}

bool vfg_fr_complex_name(uint64_t fg)
{
    char name[16];
    snprintf(name, sizeof(name), "fc%d", ((FilterGraph *)(uintptr_t)fg)->index);
    ff_thread_setname(name);
    return true;
}

bool vfg_fr_name(uint64_t fg)
{
    fg_thread_set_name((FilterGraph *)(uintptr_t)fg);
    return true;
}

bool vfg_fr_thread_frame(uint64_t thread, uint64_t *frame)
{
    *frame = (uintptr_t)((FilterGraphThread *)(uintptr_t)thread)->frame;
    return true;
}

bool vfg_fr_receive(uint64_t fg, uint64_t thread, uint64_t *status, uint64_t *index)
{
    FilterGraphPriv *p = fgp_from_fg((FilterGraph *)(uintptr_t)fg);
    FilterGraphThread *t = (FilterGraphThread *)(uintptr_t)thread;
    unsigned idx = t->next_in;
    *status = sch_filter_receive(p->sch, p->sch_idx, &idx, t->frame);
    *index = idx;
    return true;
}

bool vfg_fr_control(uint64_t fg, uint64_t graph, uint64_t frame)
{
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    FilterCommand *fc;
    av_assert0((intptr_t)f->opaque == FRAME_OPAQUE_SEND_COMMAND && f->buf[0]);
    fc = (FilterCommand *)f->buf[0]->data;
    send_command((FilterGraph *)(uintptr_t)fg, (AVFilterGraph *)(uintptr_t)graph, fc->time,
                 fc->target, fc->command, fc->arg, fc->all_filters);
    return true;
}

bool vfg_fr_payload(uint64_t input, uint64_t frame, uint64_t *subtitle, uint64_t *buffer, uint64_t *heartbeat)
{
    InputFilterPriv *p = ifp_from_ifilter((InputFilter *)(uintptr_t)input);
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    *subtitle = p->type_src == AVMEDIA_TYPE_SUBTITLE;
    *buffer = !!f->buf[0];
    *heartbeat = (intptr_t)f->opaque == FRAME_OPAQUE_SUB_HEARTBEAT;
    return true;
}

bool vfg_fr_subtitles(uint64_t input, uint64_t frame, uint64_t buffer, uint64_t *code)
{
    *code = sub2video_frame((InputFilter *)(uintptr_t)input, (AVFrame *)(uintptr_t)frame, buffer);
    return true;
}

bool vfg_fr_send(uint64_t fg, uint64_t thread, uint64_t input, uint64_t frame, uint64_t *code)
{
    *code = send_frame((FilterGraph *)(uintptr_t)fg, (FilterGraphThread *)(uintptr_t)thread, (InputFilter *)(uintptr_t)input, (AVFrame *)(uintptr_t)frame);
    return true;
}

bool vfg_fr_send_eof(uint64_t thread, uint64_t input, uint64_t frame, uint64_t *code)
{
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    av_assert1((intptr_t)f->opaque == FRAME_OPAQUE_EOF);
    *code = send_eof((FilterGraphThread *)(uintptr_t)thread, (InputFilter *)(uintptr_t)input, f->pts, f->time_base);
    return true;
}

bool vfg_fr_src_status(uint64_t input, uint64_t *status)
{
    *status = av_buffersrc_get_status(((InputFilter *)(uintptr_t)input)->filter);
    return true;
}

bool vfg_fr_close(uint64_t input)
{
    close_input(ifp_from_ifilter((InputFilter *)(uintptr_t)input));
    return true;
}

bool vfg_fr_flush(uint64_t fg, uint64_t thread, uint64_t i, uint64_t *code)
{
    OutputFilter *out = ((FilterGraph *)(uintptr_t)fg)->outputs[i];
    *code = fg_output_frame(ofp_from_ofilter(out), (FilterGraphThread *)(uintptr_t)thread, NULL);
    return true;
}

bool vfg_fr_print_flags(uint64_t *enabled, uint64_t *file)
{
    *enabled = print_graphs;
    *file = (uintptr_t)print_graphs_file;
    return true;
}

bool vfg_fr_print(uint64_t fg, uint64_t thread)
{
    print_filtergraph((FilterGraph *)(uintptr_t)fg, ((FilterGraphThread *)(uintptr_t)thread)->graph);
    return true;
}
