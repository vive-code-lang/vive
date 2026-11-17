/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native FFmpeg object and library operations for the checked filter graph. */

bool vfg_attach_start_input(uint64_t input)
{
    InputFilterPriv *p = (InputFilterPriv *)(uintptr_t)input;
    av_assert0(!p->bound);
    p->bound = 1;
    return true;
}

bool vfg_attach_types(uint64_t input, uint64_t src, uint64_t kind, uint64_t port, uint64_t *wanted, uint64_t *provided, uint64_t *stored)
{
    InputFilter *f = (InputFilter *)(uintptr_t)input;
    *wanted = f->type;
    *stored = f->type;
    if (!kind) {
        InputStream *ist = (InputStream *)(uintptr_t)src;
        *provided = ist->par->codec_type;
        *stored = ist->st->codecpar->codec_type;
    } else if (kind == 1) {
        *provided = ((Decoder *)(uintptr_t)src)->type;
    } else {
        *provided = ((FilterGraph *)(uintptr_t)src)->outputs[port]->type;
    }
    return true;
}

bool vfg_attach_wrong(uint64_t input, uint64_t src, uint64_t kind, uint64_t port)
{
    InputFilter *f = (InputFilter *)(uintptr_t)input;
    enum AVMediaType type = !kind ? ((InputStream *)(uintptr_t)src)->par->codec_type :
                            kind == 1 ? ((Decoder *)(uintptr_t)src)->type : ((FilterGraph *)(uintptr_t)src)->outputs[port]->type;
    const char *fmt = !kind ? "Tried to connect %s stream to %s filtergraph input\n" :
                       kind == 1 ? "Tried to connect %s decoder to %s filtergraph input\n" : "Tried to connect %s output to %s input\n";
    av_log(f->graph, AV_LOG_ERROR, fmt, av_get_media_type_string(type), av_get_media_type_string(f->type));
    return true;
}

bool vfg_attach_input_type(uint64_t input, uint64_t type)
{
    ((InputFilterPriv *)(uintptr_t)input)->type_src = type;
    return true;
}

bool vfg_attach_fallback(uint64_t input, uint64_t *ok)
{
    *ok = !!(((InputFilterPriv *)(uintptr_t)input)->opts.fallback = av_frame_alloc());
    return true;
}

bool vfg_attach_register(uint64_t input, uint64_t src, uint64_t kind, uint64_t view, uint64_t port, uint64_t node, uint64_t *code)
{
    InputFilterPriv *p = (InputFilterPriv *)(uintptr_t)input;
    SchedulerNode *n = (SchedulerNode *)(uintptr_t)node;
    if (!kind) {
        *code = ist_filter_add((InputStream *)(uintptr_t)src, &p->ifilter, filtergraph_is_simple(p->ifilter.graph),
                               (const ViewSpecifier *)(uintptr_t)view, &p->opts, n);
    } else if (kind == 1) {
        *code = dec_filter_add((Decoder *)(uintptr_t)src, &p->ifilter, &p->opts, (const ViewSpecifier *)(uintptr_t)view, n);
    } else {
        FilterGraph *fg = (FilterGraph *)(uintptr_t)src;
        char name[32];
        OutputFilterOptions opts = { .name = name };
        snprintf(name, sizeof(name), "fg:%d:%d", p->ifilter.graph->index, p->ifilter.index);
        *code = ofilter_bind_ifilter(fg->outputs[port], p, &opts);
        *n = SCH_FILTER_OUT(fg->index, port);
    }
    return true;
}

bool vfg_attach_copy_input_name(uint64_t input, uint64_t *ok)
{
    InputFilterPriv *p = (InputFilterPriv *)(uintptr_t)input;
    *ok = !!(p->ifilter.input_name = av_strdup(p->opts.name));
    return true;
}

bool vfg_attach_edge(uint64_t input, uint64_t node, uint64_t *code)
{
    InputFilter *f = (InputFilter *)(uintptr_t)input;
    FilterGraphPriv *g = fgp_from_fg(f->graph);
    *code = sch_connect(g->sch, *(SchedulerNode *)(uintptr_t)node, SCH_FILTER_IN(g->sch_idx, f->index));
    return true;
}

bool vfg_attach_sub_frame(uint64_t input, uint64_t *ok)
{
    *ok = !!(((InputFilterPriv *)(uintptr_t)input)->sub2video.frame = av_frame_alloc());
    return true;
}

bool vfg_attach_canvas(uint64_t input)
{
    InputFilterPriv *p = (InputFilterPriv *)(uintptr_t)input;
    p->width = p->opts.sub2video_width;
    p->height = p->opts.sub2video_height;
    p->format = AV_PIX_FMT_RGB32;
    p->time_base = AV_TIME_BASE_Q;
    av_log(p->ifilter.graph, AV_LOG_VERBOSE, "sub2video: using %dx%d canvas\n", p->width, p->height);
    return true;
}

bool vfg_attach_output_binding(uint64_t output, uint64_t opts, uint64_t encoder, uint64_t *ok)
{
    OutputFilterPriv *p = (OutputFilterPriv *)(uintptr_t)output;
    const OutputFilterOptions *o = (const OutputFilterOptions *)(uintptr_t)opts;
    av_assert0(!p->ofilter.bound);
    if (encoder) av_assert0(!o->enc || p->ofilter.type == o->enc->type);
    p->needed = p->ofilter.bound = 1;
    av_freep(&p->ofilter.linklabel);
    if (encoder) {
        p->flags |= o->flags;
        p->ts_offset = o->ts_offset;
        p->enc_timebase = o->output_tb;
        p->trim_start_us = o->trim_start_us;
        p->trim_duration_us = o->trim_duration_us;
    }
    *ok = !!(p->ofilter.output_name = av_strdup(o->name));
    return true;
}

bool vfg_attach_reference_output(uint64_t output, uint64_t input)
{
    OutputFilterPriv *p = (OutputFilterPriv *)(uintptr_t)output;
    ((InputFilterPriv *)(uintptr_t)input)->ofilter_src = &p->ofilter;
    av_strlcatf(p->log_name, sizeof(p->log_name), "->%s", p->ofilter.output_name);
    return true;
}

bool vfg_attach_copy_options(uint64_t output, uint64_t opts, uint64_t resample, uint64_t *code)
{
    OutputFilterPriv *p = (OutputFilterPriv *)(uintptr_t)output;
    const OutputFilterOptions *o = (OutputFilterOptions *)(uintptr_t)opts;
    *code = resample ? av_dict_copy(&p->swr_opts, o->swr_opts, 0) : av_dict_copy(&p->sws_opts, o->sws_opts, 0);
    return true;
}

bool vfg_attach_sample_bits(uint64_t opts, uint64_t *enabled)
{
    *enabled = !!(((OutputFilterOptions *)(uintptr_t)opts)->flags & OFILTER_FLAG_AUDIO_24BIT);
    return true;
}

bool vfg_attach_set_sample_bits(uint64_t output)
{
    av_dict_set(&((OutputFilterPriv *)(uintptr_t)output)->swr_opts, "output_sample_bits", "24", 0);
    return true;
}

bool vfg_attach_log_output(uint64_t output)
{
    OutputFilterPriv *p = (OutputFilterPriv *)(uintptr_t)output;
    FilterGraphPriv *g = fgp_from_fg(p->ofilter.graph);
    if (g->is_simple) {
        p->log_parent = NULL;
        av_strlcpy(p->log_name, g->log_name, sizeof(p->log_name));
    } else {
        av_strlcatf(p->log_name, sizeof(p->log_name), "->%s", p->ofilter.output_name);
    }
    return true;
}

bool vfg_attach_media(uint64_t output, uint64_t *type)
{
    *type = ((OutputFilter *)(uintptr_t)output)->type;
    return true;
}

bool vfg_attach_geometry(uint64_t output, uint64_t opts)
{
    OutputFilterPriv *p = (OutputFilterPriv *)(uintptr_t)output;
    const OutputFilterOptions *o = (OutputFilterOptions *)(uintptr_t)opts;
    p->width = o->width;
    p->height = o->height;
    return true;
}

bool vfg_attach_format_option(uint64_t opts, uint64_t field, uint64_t *value, uint64_t *none)
{
    const OutputFilterOptions *o = (OutputFilterOptions *)(uintptr_t)opts;
    switch (field) {
    case 0: *value = o->format; *none = AV_PIX_FMT_NONE; break;
    case 1: *value = o->color_space; *none = AVCOL_SPC_UNSPECIFIED; break;
    case 2: *value = o->color_range; *none = AVCOL_RANGE_UNSPECIFIED; break;
    case 3: *value = o->alpha_mode; *none = AVALPHA_MODE_UNSPECIFIED; break;
    case 4: *value = o->format; *none = AV_SAMPLE_FMT_NONE; break;
    case 5: *value = o->sample_rate; *none = 0; break;
    default: av_unreachable("Unknown filter option");
    }
    return true;
}

bool vfg_attach_store_option(uint64_t output, uint64_t opts, uint64_t field, uint64_t explicit)
{
    OutputFilterPriv *p = (OutputFilterPriv *)(uintptr_t)output;
    const OutputFilterOptions *o = (OutputFilterOptions *)(uintptr_t)opts;
    switch (field) {
    case 0: if (explicit) p->format = o->format; else p->pix_fmts = o->pix_fmts; break;
    case 1: if (explicit) p->color_space = o->color_space; else p->color_spaces = o->color_spaces; break;
    case 2: if (explicit) p->color_range = o->color_range; else p->color_ranges = o->color_ranges; break;
    case 3: if (explicit) p->alpha_mode = o->alpha_mode; else p->alpha_modes = o->alpha_modes; break;
    case 4: if (explicit) p->format = o->format; else p->sample_fmts = o->sample_fmts; break;
    case 5: if (explicit) p->sample_rate = o->sample_rate; else p->sample_rates = o->sample_rates; break;
    default: av_unreachable("Unknown filter option");
    }
    return true;
}

bool vfg_attach_conversion_mode(uint64_t output)
{
    OutputFilterPriv *p = (OutputFilterPriv *)(uintptr_t)output;
    fgp_from_fg(p->ofilter.graph)->disable_conversions |= !!(p->flags & OFILTER_FLAG_DISABLE_CONVERT);
    return true;
}

bool vfg_attach_previous_frame(uint64_t output, uint64_t *ok)
{
    *ok = !!(((OutputFilterPriv *)(uintptr_t)output)->fps.last_frame = av_frame_alloc());
    return true;
}

bool vfg_attach_rates(uint64_t output, uint64_t opts, uint64_t *mpeg4)
{
    OutputFilterPriv *p = (OutputFilterPriv *)(uintptr_t)output;
    const OutputFilterOptions *o = (OutputFilterOptions *)(uintptr_t)opts;
    p->fps.vsync_method = o->vsync_method;
    p->fps.framerate = o->frame_rate;
    p->fps.framerate_max = o->max_frame_rate;
    p->fps.framerate_supported = o->frame_rates;
    p->fps.dup_warning = 1000;
    *mpeg4 = o->enc && o->enc->id == AV_CODEC_ID_MPEG4;
    return true;
}

bool vfg_attach_rate_limit(uint64_t output, uint64_t clip)
{
    ((OutputFilterPriv *)(uintptr_t)output)->fps.framerate_clip = clip;
    return true;
}

bool vfg_attach_layout_args(uint64_t opts, uint64_t *allowed, uint64_t *wanted, uint64_t *count)
{
    const OutputFilterOptions *o = (OutputFilterOptions *)(uintptr_t)opts;
    *allowed = (uintptr_t)o->ch_layouts;
    *wanted = (uintptr_t)&o->ch_layout;
    *count = o->ch_layout.nb_channels;
    return true;
}

bool vfg_attach_keep_layouts(uint64_t output, uint64_t allowed)
{
    ((OutputFilterPriv *)(uintptr_t)output)->ch_layouts = (const AVChannelLayout *)(uintptr_t)allowed;
    return true;
}

bool vfg_attach_layout_info(uint64_t layout, uint64_t *order, uint64_t *channels)
{
    const AVChannelLayout *l = (AVChannelLayout *)(uintptr_t)layout;
    *order = l->order != AV_CHANNEL_ORDER_UNSPEC;
    *channels = l->nb_channels;
    return true;
}

bool vfg_attach_layout_at(uint64_t allowed, uint64_t i, uint64_t *layout, uint64_t *channels)
{
    const AVChannelLayout *l = (AVChannelLayout *)(uintptr_t)allowed + i;
    *layout = (uintptr_t)l;
    *channels = l->nb_channels;
    return true;
}

bool vfg_attach_copy_layout(uint64_t output, uint64_t layout, uint64_t *code)
{
    *code = av_channel_layout_copy(&((OutputFilterPriv *)(uintptr_t)output)->ch_layout, (AVChannelLayout *)(uintptr_t)layout);
    return true;
}

bool vfg_attach_default_layout(uint64_t output, uint64_t count)
{
    av_channel_layout_default(&((OutputFilterPriv *)(uintptr_t)output)->ch_layout, count);
    return true;
}

bool vfg_attach_choose_layout(uint64_t output, uint64_t allowed, uint64_t wanted, uint64_t *code)
{
    *code = set_channel_layout((OutputFilterPriv *)(uintptr_t)output, (const AVChannelLayout *)(uintptr_t)allowed, (const AVChannelLayout *)(uintptr_t)wanted);
    return true;
}

bool vfg_attach_encoder_edge(uint64_t output, uint64_t enc, uint64_t *code)
{
    OutputFilter *f = (OutputFilter *)(uintptr_t)output;
    FilterGraphPriv *g = fgp_from_fg(f->graph);
    *code = sch_connect(g->sch, SCH_FILTER_OUT(g->sch_idx, f->index), SCH_ENC(enc));
    return true;
}
