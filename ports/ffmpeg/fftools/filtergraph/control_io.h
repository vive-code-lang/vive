/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native FFmpeg object and library operations for the checked filter graph. */

bool vfg_ctl_new(uint64_t *cmd)
{
    *cmd = (uintptr_t)av_mallocz(sizeof(FilterCommand));
    return true;
}

bool vfg_ctl_wrap(uint64_t cmd, uint64_t *buf)
{
    *buf = (uintptr_t)av_buffer_create((uint8_t *)(uintptr_t)cmd, sizeof(FilterCommand), filter_command_free, NULL, 0);
    return true;
}

bool vfg_ctl_free(uint64_t cmd)
{
    av_free((void *)(uintptr_t)cmd);
    return true;
}

bool vfg_ctl_strings(uint64_t cmd, uint64_t target, uint64_t command, uint64_t arg, uint64_t *ok)
{
    FilterCommand *c = (FilterCommand *)(uintptr_t)cmd;
    c->target = av_strdup((const char *)(uintptr_t)target);
    c->command = av_strdup((const char *)(uintptr_t)command);
    c->arg = av_strdup((const char *)(uintptr_t)arg);
    *ok = c->target && c->command && c->arg;
    return true;
}

bool vfg_ctl_unref(uint64_t buf)
{
    AVBufferRef *b = (AVBufferRef *)(uintptr_t)buf;
    av_buffer_unref(&b);
    return true;
}

bool vfg_ctl_enqueue(uint64_t fg, uint64_t cmd, uint64_t buf, uint64_t time, uint64_t all)
{
    FilterGraphPriv *g = (FilterGraphPriv *)(uintptr_t)fg;
    FilterCommand *c = (FilterCommand *)(uintptr_t)cmd;
    c->time = *(double *)(uintptr_t)time;
    c->all_filters = all;
    g->frame->buf[0] = (AVBufferRef *)(uintptr_t)buf;
    g->frame->opaque = (void *)(intptr_t)FRAME_OPAQUE_SEND_COMMAND;
    sch_filter_command(g->sch, g->sch_idx, g->frame);
    return true;
}

bool vfg_ctl_negative(uint64_t time, uint64_t *past)
{
    *past = *(double *)(uintptr_t)time < 0;
    return true;
}

bool vfg_ctl_immediate(uint64_t fg, uint64_t graph, uint64_t target, uint64_t command, uint64_t arg, uint64_t all)
{
    char response[4096];
    int ret = avfilter_graph_send_command((AVFilterGraph *)(uintptr_t)graph, (const char *)(uintptr_t)target,
                                         (const char *)(uintptr_t)command, (const char *)(uintptr_t)arg,
                                         response, sizeof(response), all ? 0 : AVFILTER_CMD_FLAG_ONE);
    fprintf(stderr, "Command reply for stream %d: ret:%d res:\n%s", ((FilterGraph *)(uintptr_t)fg)->index, ret, response);
    return true;
}

bool vfg_ctl_unsupported(void)
{
    fprintf(stderr, "Queuing commands only on filters supporting the specific command is unsupported\n");
    return true;
}

bool vfg_ctl_timed(uint64_t graph, uint64_t time, uint64_t target, uint64_t command, uint64_t arg, uint64_t *code)
{
    *code = avfilter_graph_queue_command((AVFilterGraph *)(uintptr_t)graph, (const char *)(uintptr_t)target,
                                         (const char *)(uintptr_t)command, (const char *)(uintptr_t)arg, 0,
                                         *(double *)(uintptr_t)time);
    return true;
}

bool vfg_ctl_timed_error(uint64_t code)
{
    fprintf(stderr, "Queuing command failed with error %s\n", av_err2str((int)code));
    return true;
}

bool vfg_ctl_new_pad(uint64_t fg, uint64_t input, uint64_t *pad)
{
    FilterGraph *g = (FilterGraph *)(uintptr_t)fg;
    *pad = input ? (uintptr_t)allocate_array_elem(&g->inputs, sizeof(InputFilterPriv), &g->nb_inputs) :
                   (uintptr_t)allocate_array_elem(&g->outputs, sizeof(OutputFilterPriv), &g->nb_outputs);
    return true;
}

bool vfg_ctl_input_graph(uint64_t pad, uint64_t fg)
{
    ((InputFilter *)(uintptr_t)pad)->graph = (FilterGraph *)(uintptr_t)fg;
    return true;
}

bool vfg_ctl_input_frame(uint64_t pad, uint64_t *ok)
{
    *ok = !!(((InputFilterPriv *)(uintptr_t)pad)->frame = av_frame_alloc());
    return true;
}

bool vfg_ctl_input_defaults(uint64_t pad, uint64_t fg)
{
    InputFilterPriv *p = (InputFilterPriv *)(uintptr_t)pad;
    p->ifilter.index = ((FilterGraph *)(uintptr_t)fg)->nb_inputs - 1;
    p->format = -1;
    p->color_space = AVCOL_SPC_UNSPECIFIED;
    p->color_range = AVCOL_RANGE_UNSPECIFIED;
    p->alpha_mode = AVALPHA_MODE_UNSPECIFIED;
    return true;
}

bool vfg_ctl_input_fifo(uint64_t pad, uint64_t *ok)
{
    *ok = !!(((InputFilterPriv *)(uintptr_t)pad)->frame_queue = av_fifo_alloc2(8, sizeof(AVFrame *), AV_FIFO_FLAG_AUTO_GROW));
    return true;
}

bool vfg_ctl_output_defaults(uint64_t pad, uint64_t fg, uint64_t type)
{
    FilterGraph *g = (FilterGraph *)(uintptr_t)fg;
    OutputFilterPriv *p = (OutputFilterPriv *)(uintptr_t)pad;
    p->ofilter.class = &ofilter_class;
    p->log_parent = g;
    p->ofilter.graph = g;
    p->ofilter.type = type;
    p->format = -1;
    p->color_space = AVCOL_SPC_UNSPECIFIED;
    p->color_range = AVCOL_RANGE_UNSPECIFIED;
    p->alpha_mode = AVALPHA_MODE_UNSPECIFIED;
    p->ofilter.index = g->nb_outputs - 1;
    snprintf(p->log_name, sizeof(p->log_name), "%co%d", av_get_media_type_string(type)[0], p->ofilter.index);
    return true;
}

bool vfg_ctl_fifo(uint64_t fg, uint64_t idx, uint64_t *fifo)
{
    *fifo = (uintptr_t)ifp_from_ifilter(((FilterGraph *)(uintptr_t)fg)->inputs[idx])->frame_queue;
    return true;
}

bool vfg_ctl_read_one(uint64_t fifo, uint64_t *ok, uint64_t *frame)
{
    AVFrame *f = NULL;
    *ok = av_fifo_read((AVFifo *)(uintptr_t)fifo, &f, 1) >= 0;
    *frame = (uintptr_t)f;
    return true;
}

bool vfg_ctl_end_fifo(uint64_t fg, uint64_t idx)
{
    av_fifo_freep2(&ifp_from_ifilter(((FilterGraph *)(uintptr_t)fg)->inputs[idx])->frame_queue);
    return true;
}

bool vfg_ctl_free_pad(uint64_t fg, uint64_t idx, uint64_t input)
{
    FilterGraph *g = (FilterGraph *)(uintptr_t)fg;
    if (input) {
        InputFilter *f = g->inputs[idx];
        InputFilterPriv *p = ifp_from_ifilter(f);
        av_frame_free(&p->sub2video.frame);
        av_frame_free(&p->frame);
        av_frame_free(&p->opts.fallback);
        av_buffer_unref(&p->hw_frames_ctx);
        av_freep(&f->linklabel);
        av_freep(&p->opts.name);
        av_frame_side_data_free(&p->side_data, &p->nb_side_data);
        av_freep(&f->name);
        av_freep(&f->input_name);
        av_freep(&g->inputs[idx]);
    } else {
        OutputFilter *f = g->outputs[idx];
        OutputFilterPriv *p = ofp_from_ofilter(f);
        av_frame_free(&p->fps.last_frame);
        av_dict_free(&p->sws_opts);
        av_dict_free(&p->swr_opts);
        av_freep(&f->linklabel);
        av_freep(&f->name);
        av_freep(&f->output_name);
        av_freep(&f->apad);
        av_channel_layout_uninit(&p->ch_layout);
        av_frame_side_data_free(&p->side_data, &p->nb_side_data);
        av_freep(&g->outputs[idx]);
    }
    return true;
}

bool vfg_ctl_free_array(uint64_t fg, uint64_t input)
{
    FilterGraph *g = (FilterGraph *)(uintptr_t)fg;
    if (input) av_freep(&g->inputs);
    else       av_freep(&g->outputs);
    return true;
}

bool vfg_ctl_free_graph(uint64_t fg, uint64_t address)
{
    FilterGraphPriv *p = (FilterGraphPriv *)(uintptr_t)fg;
    av_freep(&p->fg.graph_desc);
    av_frame_free(&p->frame);
    av_frame_free(&p->frame_enc);
    av_freep((FilterGraph **)(uintptr_t)address);
    return true;
}

bool vfg_ctl_pad_count(uint64_t link, uint64_t input, uint64_t *n)
{
    AVFilterContext *f = ((AVFilterInOut *)(uintptr_t)link)->filter_ctx;
    *n = input ? f->nb_inputs : f->nb_outputs;
    return true;
}

bool vfg_ctl_describe(uint64_t link, uint64_t input, uint64_t short_name, uint64_t *name)
{
    AVFilterInOut *l = (AVFilterInOut *)(uintptr_t)link;
    AVFilterContext *f = l->filter_ctx;
    *name = short_name ? (uintptr_t)av_strdup(f->filter->name) :
                         (uintptr_t)av_asprintf("%s:%s", f->filter->name, avfilter_pad_get_name(input ? f->input_pads : f->output_pads, l->pad_idx));
    return true;
}
