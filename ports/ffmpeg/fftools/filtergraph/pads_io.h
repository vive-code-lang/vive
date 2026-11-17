/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native FFmpeg object and library operations for the checked filter graph. */

bool vfg_pad_lookup(uint64_t name, uint64_t *filter)
{
    *filter = (uintptr_t)avfilter_get_by_name((const char *)(uintptr_t)name);
    return true;
}

bool vfg_pad_chain_info(uint64_t last, uint64_t slot, uint64_t *previous, uint64_t *index, uint64_t *graph)
{
    AVFilterContext *f = *(AVFilterContext **)(uintptr_t)last;
    *previous = (uintptr_t)f;
    *index = *(int *)(uintptr_t)slot;
    *graph = (uintptr_t)f->graph;
    return true;
}

bool vfg_pad_create(uint64_t graph, uint64_t filter, uint64_t name, uint64_t args, uint64_t *status, uint64_t *created)
{
    AVFilterContext *f = NULL;
    *status = avfilter_graph_create_filter(&f, (const AVFilter *)(uintptr_t)filter,
                                           (const char *)(uintptr_t)name, (const char *)(uintptr_t)args,
                                           NULL, (AVFilterGraph *)(uintptr_t)graph);
    *created = (uintptr_t)f;
    return true;
}

bool vfg_pad_alloc(uint64_t graph, uint64_t filter, uint64_t name, uint64_t *created)
{
    *created = (uintptr_t)avfilter_graph_alloc_filter((AVFilterGraph *)(uintptr_t)graph,
                                                      (const AVFilter *)(uintptr_t)filter, (const char *)(uintptr_t)name);
    return true;
}

bool vfg_pad_link(uint64_t from, uint64_t out, uint64_t to, uint64_t input, uint64_t *status)
{
    *status = avfilter_link((AVFilterContext *)(uintptr_t)from, out, (AVFilterContext *)(uintptr_t)to, input);
    return true;
}

bool vfg_pad_advance(uint64_t last, uint64_t slot, uint64_t created)
{
    *(AVFilterContext **)(uintptr_t)last = (AVFilterContext *)(uintptr_t)created;
    *(int *)(uintptr_t)slot = 0;
    return true;
}

bool vfg_pad_trim_names(uint64_t previous, uint64_t index, uint64_t *media, uint64_t *video, uint64_t *audio)
{
    AVFilterContext *ctx = (AVFilterContext *)(uintptr_t)previous;
    *media = avfilter_pad_get_type(ctx->output_pads, index);
    *video = (uintptr_t)"trim";
    *audio = (uintptr_t)"atrim";
    return true;
}

bool vfg_pad_trim_missing(uint64_t logctx, uint64_t name)
{
    av_log((void *)(uintptr_t)logctx, AV_LOG_ERROR, "%s filter not present, cannot limit recording time.\n",
           (const char *)(uintptr_t)name);
    return true;
}

bool vfg_pad_trim_error(uint64_t ctx, uint64_t name)
{
    av_log((void *)(uintptr_t)ctx, AV_LOG_ERROR, "Error configuring the %s filter", (const char *)(uintptr_t)name);
    return true;
}

bool vfg_pad_set_trim(uint64_t ctx, uint64_t start, uint64_t value, uint64_t *status)
{
    *status = av_opt_set_int((void *)(uintptr_t)ctx, start ? "starti" : "durationi", (int64_t)value, AV_OPT_SEARCH_CHILDREN);
    return true;
}

bool vfg_pad_init_trim(uint64_t ctx, uint64_t *status)
{
    *status = avfilter_init_str((AVFilterContext *)(uintptr_t)ctx, NULL);
    return true;
}

bool vfg_pad_choice(uint64_t ctx, uint64_t field, uint64_t *value, uint64_t *none, uint64_t *list)
{
    OutputFilterPriv *p = ((VFGPad *)(uintptr_t)ctx)->output;
    switch (field) {
    case 0: *value = (int)p->format; *none = (int)AV_PIX_FMT_NONE; *list = (uintptr_t)p->pix_fmts; break;
    case 1: *value = (int)p->format; *none = (int)AV_SAMPLE_FMT_NONE; *list = (uintptr_t)p->sample_fmts; break;
    case 2: *value = (int)p->sample_rate; *none = (int)0; *list = (uintptr_t)p->sample_rates; break;
    case 3: *value = (int)p->color_space; *none = (int)AVCOL_SPC_UNSPECIFIED; *list = (uintptr_t)p->color_spaces; break;
    case 4: *value = (int)p->color_range; *none = (int)AVCOL_RANGE_UNSPECIFIED; *list = (uintptr_t)p->color_ranges; break;
    case 5: *value = (int)p->alpha_mode; *none = (int)AVALPHA_MODE_UNSPECIFIED; *list = (uintptr_t)p->alpha_modes; break;
    default:
        *value = av_channel_layout_check(&p->ch_layout) ? (uintptr_t)&p->ch_layout : 0;
        *none = 0;
        *list = (uintptr_t)p->ch_layouts;
    }
    return true;
}

bool vfg_pad_item(uint64_t field, uint64_t list, uint64_t i, uint64_t *value)
{
    switch (field) {
    case 0: *value = (int)((const enum AVPixelFormat *)(uintptr_t)list)[i]; break;
    case 1: *value = (int)((const enum AVSampleFormat *)(uintptr_t)list)[i]; break;
    case 2: *value = (int)((const int *)(uintptr_t)list)[i]; break;
    case 3: *value = (int)((const enum AVColorSpace *)(uintptr_t)list)[i]; break;
    case 4: *value = (int)((const enum AVColorRange *)(uintptr_t)list)[i]; break;
    case 5: *value = (int)((const enum AVAlphaMode *)(uintptr_t)list)[i]; break;
    default: {
        const AVChannelLayout *layout = (const AVChannelLayout *)(uintptr_t)list + i;
        *value = layout->nb_channels ? (uintptr_t)layout : 0;
    }
    }
    return true;
}

bool vfg_pad_print_header(uint64_t ctx, uint64_t field)
{
    static const char *const names[] = { "pix_fmts", "sample_fmts", "sample_rates", "color_spaces",
                                        "color_ranges", "alpha_modes", "channel_layouts" };
    av_bprintf(&((VFGPad *)(uintptr_t)ctx)->options, "%s=", names[field]);
    return true;
}

bool vfg_pad_print_value(uint64_t ctx, uint64_t field, uint64_t value, uint64_t listed)
{
    AVBPrint *b = &((VFGPad *)(uintptr_t)ctx)->options;
    const char *name;
    switch (field) {
    case 0: name = av_get_pix_fmt_name((int)value); break;
    case 1: name = av_get_sample_fmt_name((int)value); break;
    case 2: av_bprintf(b, listed ? "%d|" : "%d", (int)value); return true;
    case 3: name = av_color_space_name((int)value); break;
    case 4: name = av_color_range_name((int)value); break;
    case 5: name = av_alpha_mode_name((int)value); break;
    default:
        av_channel_layout_describe_bprint((const AVChannelLayout *)(uintptr_t)value, b);
        if (listed) av_bprintf(b, "|");
        return true;
    }
    av_bprintf(b, listed ? "%s|" : "%s", name);
    return true;
}

bool vfg_pad_separator(uint64_t ctx, uint64_t byte)
{
    av_bprint_chars(&((VFGPad *)(uintptr_t)ctx)->options, byte, 1);
    return true;
}

bool vfg_pad_remove_separator(uint64_t ctx)
{
    AVBPrint *b = &((VFGPad *)(uintptr_t)ctx)->options;
    if (b->len) b->str[--b->len] = 0;
    return true;
}

bool vfg_pad_begin_formats(uint64_t ctx)
{
    av_bprint_init(&((VFGPad *)(uintptr_t)ctx)->options, 0, AV_BPRINT_SIZE_UNLIMITED);
    return true;
}

bool vfg_pad_format_length(uint64_t ctx, uint64_t *complete, uint64_t *length)
{
    AVBPrint *b = &((VFGPad *)(uintptr_t)ctx)->options;
    *complete = av_bprint_is_complete(b);
    *length = b->len;
    return true;
}

bool vfg_pad_end_formats(uint64_t ctx)
{
    av_bprint_finalize(&((VFGPad *)(uintptr_t)ctx)->options, NULL);
    return true;
}

bool vfg_pad_matrix(uint64_t ctx, uint64_t *angle, uint64_t *xx, uint64_t *yx, uint64_t *yy)
{
    VFGPad *p = (VFGPad *)(uintptr_t)ctx;
    int32_t *matrix = p->input ? p->input->displaymatrix : p->output->displaymatrix;
    p->theta = get_rotation(matrix);
    memcpy(angle, &p->theta, sizeof(p->theta));
    *xx = matrix[0];
    *yx = matrix[3];
    *yy = matrix[4];
    return true;
}

bool vfg_pad_insert_effect(uint64_t ctx, uint64_t code, uint64_t *status)
{
    VFGPad *p = (VFGPad *)(uintptr_t)ctx;
    static const char *const names[] = { "crop", "hflip", "vflip", "transpose",
                                         "transpose", "transpose", "transpose", "rotate" };
    static const char *const args[] = { NULL, NULL, NULL, "clock", "clock_flip",
                                        "cclock", "cclock_flip", NULL };
    char value[64];
    const char *arg = args[code];
    if (!code) {
        unsigned l, r, t, b;
        if (p->input) {
            l = p->input->opts.crop_left; r = p->input->opts.crop_right;
            t = p->input->opts.crop_top;  b = p->input->opts.crop_bottom;
        } else {
            l = p->output->crop_left; r = p->output->crop_right;
            t = p->output->crop_top;  b = p->output->crop_bottom;
        }
        snprintf(value, sizeof(value), "w=iw-%u-%u:h=ih-%u-%u:x=%u:y=%u", l, r, t, b, l, t);
        arg = value;
    } else if (code == 7) {
        snprintf(value, sizeof(value), "%f*PI/180", p->theta);
        arg = value;
    }
    *status = insert_filter(&p->last, &p->last_pad, names[code], arg);
    return true;
}

bool vfg_pad_flags(uint64_t ctx, uint64_t *crop, uint64_t *autorotate, uint64_t *autoscale)
{
    VFGPad *p = (VFGPad *)(uintptr_t)ctx;
    if (p->input) {
        *crop = !!(p->input->opts.flags & IFILTER_FLAG_CROP);
        *autorotate = !!(p->input->opts.flags & IFILTER_FLAG_AUTOROTATE);
        *autoscale = 0;
    } else {
        *crop = !!(p->output->flags & OFILTER_FLAG_CROP);
        *autorotate = !!(p->output->flags & OFILTER_FLAG_AUTOROTATE);
        *autoscale = !!(p->output->flags & OFILTER_FLAG_AUTOSCALE);
    }
    return true;
}

bool vfg_pad_rotation_done(uint64_t ctx, uint64_t applied)
{
    VFGPad *p = (VFGPad *)(uintptr_t)ctx;
    if (p->input) p->input->displaymatrix_applied = applied;
    else av_frame_side_data_remove(&p->output->side_data, &p->output->nb_side_data, AV_FRAME_DATA_DISPLAYMATRIX);
    return true;
}

bool vfg_pad_sink(uint64_t ctx, uint64_t audio, uint64_t *status)
{
    VFGPad *p = (VFGPad *)(uintptr_t)ctx;
    OutputFilter *out = &p->output->ofilter;
    char name[255];
    snprintf(name, sizeof(name), "out_%s", out->output_name);
    *status = avfilter_graph_create_filter(&out->filter, avfilter_get_by_name(audio ? "abuffersink" : "buffersink"),
                                           name, NULL, NULL, p->graph);
    return true;
}

bool vfg_pad_scale_args(uint64_t ctx, uint64_t *width, uint64_t *height, uint64_t *dict)
{
    VFGPad *p = (VFGPad *)(uintptr_t)ctx;
    *width = p->output->width;
    *height = p->output->height;
    *dict = (uintptr_t)p->output->sws_opts;
    snprintf(p->scaler_args, sizeof(p->scaler_args), "%d:%d", p->output->width, p->output->height);
    return true;
}

bool vfg_pad_next_scale_option(uint64_t ctx, uint64_t dict, uint64_t prior, uint64_t *entry)
{
    VFGPad *p = (VFGPad *)(uintptr_t)ctx;
    const AVDictionaryEntry *e = av_dict_iterate((const AVDictionary *)(uintptr_t)dict,
                                                 (const AVDictionaryEntry *)(uintptr_t)prior);
    if (e) av_strlcatf(p->scaler_args, sizeof(p->scaler_args), ":%s=%s", e->key, e->value);
    *entry = (uintptr_t)e;
    return true;
}

bool vfg_pad_create_stage(uint64_t ctx, uint64_t which, uint64_t *status, uint64_t *created)
{
    VFGPad *p = (VFGPad *)(uintptr_t)ctx;
    OutputFilter *output = &p->output->ofilter;
    char name[255];
    const char *kind, *id, *args;
    AVFilterContext *f = NULL;
    switch (which) {
    case 0:
        snprintf(name, sizeof(name), "scaler_out_%s", output->output_name);
        kind = "scale"; id = name; args = p->scaler_args;
        break;
    case 1:
        kind = id = "format"; args = p->options.str;
        break;
    case 2:
        snprintf(name, sizeof(name), "format_out_%s", output->output_name);
        kind = "aformat"; id = name; args = p->options.str;
        break;
    default:
        av_log(output, AV_LOG_INFO, "-apad is forwarded to lavfi similarly to -af apad=%s.\n", output->apad);
        kind = id = "apad"; args = output->apad;
    }
    *status = avfilter_graph_create_filter(&f, avfilter_get_by_name(kind), id, args, NULL, p->graph);
    *created = (uintptr_t)f;
    return true;
}

bool vfg_pad_link_stage(uint64_t ctx, uint64_t created, uint64_t *status)
{
    VFGPad *p = (VFGPad *)(uintptr_t)ctx;
    AVFilterContext *f = (AVFilterContext *)(uintptr_t)created;
    int ret = avfilter_link(p->last, p->last_pad, f, 0);
    if (ret >= 0) {
        p->last = f;
        p->last_pad = 0;
    }
    *status = ret;
    return true;
}

bool vfg_pad_check_conversion(uint64_t ctx)
{
    OutputFilterPriv *o = ((VFGPad *)(uintptr_t)ctx)->output;
    av_assert0(!(o->flags & OFILTER_FLAG_DISABLE_CONVERT) || o->format != AV_PIX_FMT_NONE || !o->pix_fmts);
    return true;
}

bool vfg_pad_need_silence(uint64_t ctx, uint64_t *apad)
{
    *apad = (uintptr_t)((VFGPad *)(uintptr_t)ctx)->output->ofilter.apad;
    return true;
}

bool vfg_pad_has_source(uint64_t ctx)
{
    ((VFGPad *)(uintptr_t)ctx)->fgp->have_sources = 1;
    return true;
}

bool vfg_pad_trim_and_name(uint64_t ctx, uint64_t audio, uint64_t *status)
{
    VFGPad *p = (VFGPad *)(uintptr_t)ctx;
    char name[255];
    int64_t start, duration;
    if (p->input) {
        InputFilterOptions *o = &p->input->opts;
        snprintf(name, sizeof(name), audio ? "trim for input stream %s" : "trim_in_%s", o->name);
        start = o->trim_start_us; duration = o->trim_end_us;
    } else {
        OutputFilterPriv *o = p->output;
        snprintf(name, sizeof(name), audio ? "trim for output %s" : "trim_out_%s", o->ofilter.output_name);
        start = o->trim_start_us; duration = o->trim_duration_us;
    }
    *status = insert_trim(p->fgp, start, duration, &p->last, &p->last_pad, name);
    return true;
}

bool vfg_pad_finish_link(uint64_t ctx, uint64_t *status)
{
    VFGPad *p = (VFGPad *)(uintptr_t)ctx;
    *status = p->input ? avfilter_link(p->last, 0, p->point->filter_ctx, p->point->pad_idx) :
                         avfilter_link(p->last, p->last_pad, p->output->ofilter.filter, 0);
    return true;
}

bool vfg_pad_invalid_media(void)
{
    av_assert0(0);
    return true;
}

bool vfg_pad_alloc_params(uint64_t *params)
{
    *params = (uintptr_t)av_buffersrc_parameters_alloc();
    return true;
}

bool vfg_pad_free_params(uint64_t params)
{
    av_free((void *)(uintptr_t)params);
    return true;
}

bool vfg_pad_input_video(uint64_t ctx, uint64_t *subtitle, uint64_t *sar_den)
{
    InputFilterPriv *p = ((VFGPad *)(uintptr_t)ctx)->input;
    *subtitle = p->type_src == AVMEDIA_TYPE_SUBTITLE;
    *sar_den = p->sample_aspect_ratio.den;
    return true;
}

bool vfg_pad_subtitle_reset(uint64_t ctx)
{
    sub2video_prepare(((VFGPad *)(uintptr_t)ctx)->input);
    return true;
}

bool vfg_pad_alloc_video_source(uint64_t ctx, uint64_t *created)
{
    VFGPad *p = (VFGPad *)(uintptr_t)ctx;
    char name[255];
    snprintf(name, sizeof(name), "graph %d input from stream %s", p->fgp->fg.index, p->input->opts.name);
    p->input->ifilter.filter = avfilter_graph_alloc_filter(p->graph, avfilter_get_by_name("buffer"), name);
    *created = (uintptr_t)p->input->ifilter.filter;
    return true;
}

bool vfg_pad_set_video_params(uint64_t ctx, uint64_t params, uint64_t valid_sar)
{
    InputFilterPriv *i = ((VFGPad *)(uintptr_t)ctx)->input;
    AVBufferSrcParameters *par = (AVBufferSrcParameters *)(uintptr_t)params;
    par->format = i->format;
    par->time_base = i->time_base;
    par->frame_rate = i->opts.framerate;
    par->width = i->width; par->height = i->height;
    par->sample_aspect_ratio = valid_sar ? i->sample_aspect_ratio : (AVRational){ 0, 1 };
    par->color_space = i->color_space; par->color_range = i->color_range;
    par->alpha_mode = i->alpha_mode;
    par->hw_frames_ctx = i->hw_frames_ctx;
    par->side_data = i->side_data;
    par->nb_side_data = i->nb_side_data;
    return true;
}

bool vfg_pad_set_audio_params(uint64_t ctx, uint64_t params)
{
    InputFilterPriv *i = ((VFGPad *)(uintptr_t)ctx)->input;
    AVBufferSrcParameters *par = (AVBufferSrcParameters *)(uintptr_t)params;
    par->side_data = i->side_data;
    par->nb_side_data = i->nb_side_data;
    return true;
}

bool vfg_pad_apply_params(uint64_t ctx, uint64_t params, uint64_t *status)
{
    InputFilterPriv *i = ((VFGPad *)(uintptr_t)ctx)->input;
    *status = av_buffersrc_parameters_set(i->ifilter.filter, (AVBufferSrcParameters *)(uintptr_t)params);
    return true;
}

bool vfg_pad_init_source(uint64_t ctx, uint64_t *status)
{
    VFGPad *p = (VFGPad *)(uintptr_t)ctx;
    p->last = p->input->ifilter.filter;
    *status = avfilter_init_dict(p->last, NULL);
    return true;
}

bool vfg_pad_hardware(uint64_t ctx, uint64_t *active)
{
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(((VFGPad *)(uintptr_t)ctx)->input->format);
    av_assert0(desc);
    *active = !!(desc->flags & AV_PIX_FMT_FLAG_HWACCEL);
    return true;
}

bool vfg_pad_layout_info(uint64_t ctx, uint64_t *valid, uint64_t *order)
{
    const AVChannelLayout *layout = &((VFGPad *)(uintptr_t)ctx)->input->ch_layout;
    *valid = av_channel_layout_check(layout);
    *order = layout->order;
    return true;
}

bool vfg_pad_audio_source(uint64_t ctx, uint64_t layout, uint64_t *status)
{
    VFGPad *p = (VFGPad *)(uintptr_t)ctx;
    InputFilterPriv *i = p->input;
    AVBPrint args;
    char name[255];
    av_bprint_init(&args, 0, AV_BPRINT_SIZE_AUTOMATIC);
    av_bprintf(&args, "time_base=%d/%d:sample_rate=%d:sample_fmt=%s",
               i->time_base.num, i->time_base.den, i->sample_rate, av_get_sample_fmt_name(i->format));
    if (layout) {
        av_bprintf(&args, ":channel_layout=");
        av_channel_layout_describe_bprint(&i->ch_layout, &args);
    } else
        av_bprintf(&args, ":channels=%d", i->ch_layout.nb_channels);
    snprintf(name, sizeof(name), "graph_%d_in_%s", p->fgp->fg.index, i->opts.name);
    *status = avfilter_graph_create_filter(&i->ifilter.filter, avfilter_get_by_name("abuffer"),
                                           name, args.str, NULL, p->graph);
    p->last = i->ifilter.filter;
    return true;
}
