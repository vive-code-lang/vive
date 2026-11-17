/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native FFmpeg object and library operations for the checked filter graph. */

bool vfg_new_graph(uint64_t *fg)
{
    *fg = (uintptr_t)av_mallocz(sizeof(FilterGraphPriv));
    return true;
}

bool vfg_drop_description(uint64_t ptr)
{
    av_freep((char **)(uintptr_t)ptr);
    return true;
}

bool vfg_register_graph(uint64_t fg, uint64_t *err)
{
    FilterGraph *g = (FilterGraph *)(uintptr_t)fg;
    int ret = av_dynarray_add_nofree(&filtergraphs, &nb_filtergraphs, g);
    if (ret >= 0) g->index = nb_filtergraphs - 1;
    *err = ret;
    return true;
}

bool vfg_publish_graph(uint64_t address, uint64_t fg)
{
    FilterGraph *g = (FilterGraph *)(uintptr_t)fg;
    *(FilterGraph **)(uintptr_t)address = g;
    g->index = -1;
    return true;
}

bool vfg_release_partial(uint64_t fg)
{
    av_free((void *)(uintptr_t)fg);
    return true;
}

bool vfg_initialize(uint64_t fg, uint64_t desc, uint64_t sch)
{
    FilterGraphPriv *p = (FilterGraphPriv *)(uintptr_t)fg;
    char **description = (char **)(uintptr_t)desc;
    p->fg.class = &fg_class;
    p->fg.graph_desc = *description;
    *description = NULL;
    p->disable_conversions = !auto_conversion_filters;
    p->nb_threads = -1;
    p->sch = (Scheduler *)(uintptr_t)sch;
    snprintf(p->log_name, sizeof(p->log_name), "fc#%d", p->fg.index);
    return true;
}

bool vfg_work_frames(uint64_t fg, uint64_t *ok)
{
    FilterGraphPriv *p = (FilterGraphPriv *)(uintptr_t)fg;
    p->frame = av_frame_alloc();
    p->frame_enc = av_frame_alloc();
    *ok = p->frame && p->frame_enc;
    return true;
}

bool vfg_probe_graph(uint64_t *graph)
{
    AVFilterGraph *g = avfilter_graph_alloc();
    if (g) g->nb_threads = 1;
    *graph = (uintptr_t)g;
    return true;
}

bool vfg_probe_parse(uint64_t ctx, uint64_t fg, uint64_t graph, uint64_t *err)
{
    VFGLinks *links = (VFGLinks *)(uintptr_t)ctx;
    FilterGraph *g = (FilterGraph *)(uintptr_t)fg;
    *err = graph_parse(g, (AVFilterGraph *)(uintptr_t)graph, g->graph_desc, &links->inputs, &links->outputs, hw_device_for_filter());
    return true;
}

bool vfg_filter_count(uint64_t graph, uint64_t *n)
{
    *n = ((AVFilterGraph *)(uintptr_t)graph)->nb_filters;
    return true;
}

bool vfg_source_properties(uint64_t graph, uint64_t i, uint64_t *pads, uint64_t *dynamic, uint64_t *apad)
{
    const AVFilter *f = ((AVFilterGraph *)(uintptr_t)graph)->filters[i]->filter;
    *pads = avfilter_filter_pad_count(f, 0);
    *dynamic = !!(f->flags & AVFILTER_FLAG_DYNAMIC_INPUTS);
    *apad = !strcmp(f->name, "apad");
    return true;
}

bool vfg_mark_sources(uint64_t fg)
{
    ((FilterGraphPriv *)(uintptr_t)fg)->have_sources = 1;
    return true;
}

bool vfg_first_link(uint64_t ctx, uint64_t input, uint64_t *link)
{
    VFGLinks *links = (VFGLinks *)(uintptr_t)ctx;
    *link = (uintptr_t)(input ? links->inputs : links->outputs);
    return true;
}

bool vfg_next_link(uint64_t link, uint64_t *value)
{
    *value = (uintptr_t)((AVFilterInOut *)(uintptr_t)link)->next;
    return true;
}

bool vfg_allocate_pad(uint64_t fg, uint64_t link, uint64_t input, uint64_t *pad, uint64_t *type)
{
    FilterGraph *g = (FilterGraph *)(uintptr_t)fg;
    AVFilterInOut *l = (AVFilterInOut *)(uintptr_t)link;
    if (input) {
        InputFilter *p = ifilter_alloc(g);
        *pad = (uintptr_t)p;
        *type = p ? (p->type = avfilter_pad_get_type(l->filter_ctx->input_pads, l->pad_idx)) : AVMEDIA_TYPE_UNKNOWN;
    } else {
        *type = avfilter_pad_get_type(l->filter_ctx->output_pads, l->pad_idx);
        *pad = (uintptr_t)ofilter_alloc(g, *type);
    }
    return true;
}

bool vfg_pad_label(uint64_t pad, uint64_t link, uint64_t input)
{
    AVFilterInOut *l = (AVFilterInOut *)(uintptr_t)link;
    if (input) {
        InputFilter *p = (InputFilter *)(uintptr_t)pad;
        p->linklabel = l->name;
    } else {
        ((OutputFilter *)(uintptr_t)pad)->linklabel = l->name;
    }
    l->name = NULL;
    return true;
}

bool vfg_pad_description(uint64_t fg, uint64_t pad, uint64_t link, uint64_t input, uint64_t *ok)
{
    char *name = describe_filter_link((FilterGraph *)(uintptr_t)fg, (AVFilterInOut *)(uintptr_t)link, input);
    if (input) ((InputFilter *)(uintptr_t)pad)->name = name;
    else       ((OutputFilter *)(uintptr_t)pad)->name = name;
    *ok = !!name;
    return true;
}

bool vfg_unsupported_input(uint64_t fg)
{
    av_log((void *)(uintptr_t)fg, AV_LOG_FATAL, "Only video and audio filters supported currently.\n");
    return true;
}

bool vfg_source_options(uint64_t pad, uint64_t opts)
{
    OutputFilterPriv *p = (OutputFilterPriv *)(uintptr_t)pad;
    const OutputFilterOptions *o = (OutputFilterOptions *)(uintptr_t)opts;
    const AVFrameSideData *sd;
    p->flags = o->flags;
    p->side_data = o->side_data;
    p->nb_side_data = o->nb_side_data;
    p->crop_top = o->crop_top;
    p->crop_bottom = o->crop_bottom;
    p->crop_left = o->crop_left;
    p->crop_right = o->crop_right;
    sd = av_frame_side_data_get(p->side_data, p->nb_side_data, AV_FRAME_DATA_DISPLAYMATRIX);
    if (sd) memcpy(p->displaymatrix, sd->data, sizeof(p->displaymatrix));
    return true;
}

bool vfg_no_outputs(uint64_t fg)
{
    av_log((void *)(uintptr_t)fg, AV_LOG_FATAL, "A filtergraph has zero outputs, this is not supported\n");
    return true;
}

bool vfg_add_graph(uint64_t fg, uint64_t sch, uint64_t *id)
{
    FilterGraphPriv *p = (FilterGraphPriv *)(uintptr_t)fg;
    *id = sch_add_filtergraph((Scheduler *)(uintptr_t)sch, p->fg.nb_inputs, p->fg.nb_outputs, filter_thread, p);
    return true;
}

bool vfg_set_schedule(uint64_t fg, uint64_t id)
{
    ((FilterGraphPriv *)(uintptr_t)fg)->sch_idx = id;
    return true;
}

bool vfg_free_probe(uint64_t ctx, uint64_t graph)
{
    VFGLinks *links = (VFGLinks *)(uintptr_t)ctx;
    AVFilterGraph *g = (AVFilterGraph *)(uintptr_t)graph;
    avfilter_inout_free(&links->inputs);
    avfilter_inout_free(&links->outputs);
    avfilter_graph_free(&g);
    return true;
}

bool vfg_make_graph(uint64_t address, uint64_t desc, uint64_t sch, uint64_t *code)
{
    *code = fg_create((FilterGraph **)(uintptr_t)address, (char **)(uintptr_t)desc, (Scheduler *)(uintptr_t)sch, NULL);
    return true;
}

bool vfg_simple_fields(uint64_t address, uint64_t ist, uint64_t opts, uint64_t *fg, uint64_t *type)
{
    FilterGraphPriv *p = fgp_from_fg(*(FilterGraph **)(uintptr_t)address);
    InputStream *stream = (InputStream *)(uintptr_t)ist;
    const OutputFilterOptions *o = (OutputFilterOptions *)(uintptr_t)opts;
    *fg = (uintptr_t)p;
    *type = stream->par->codec_type;
    p->is_simple = 1;
    snprintf(p->log_name, sizeof(p->log_name), "%cf%s", av_get_media_type_string(*type)[0], o->name);
    return true;
}

bool vfg_simple_error(uint64_t fg, uint64_t desc, uint64_t type, uint64_t kind)
{
    FilterGraph *g = (FilterGraph *)(uintptr_t)fg;
    if (!kind)
        av_log(g, AV_LOG_ERROR, "Simple filtergraph '%s' was expected to have exactly 1 input and 1 output. "
               "However, it had %d input(s) and %d output(s). Please adjust, or use a complex filtergraph (-filter_complex) instead.\n",
               *(char **)(uintptr_t)desc, g->nb_inputs, g->nb_outputs);
    else
        av_log(g, AV_LOG_ERROR, "Filtergraph has a %s output, cannot connect it to %s output stream\n",
               av_get_media_type_string(g->outputs[0]->type), av_get_media_type_string(type));
    return true;
}

bool vfg_output_type(uint64_t fg, uint64_t idx, uint64_t *type)
{
    *type = ((FilterGraph *)(uintptr_t)fg)->outputs[idx]->type;
    return true;
}

bool vfg_simple_bind_input(uint64_t fg, uint64_t ist, uint64_t opts, uint64_t *code)
{
    *code = ifilter_bind_ist(((FilterGraph *)(uintptr_t)fg)->inputs[0], (InputStream *)(uintptr_t)ist, ((OutputFilterOptions *)(uintptr_t)opts)->vs);
    return true;
}

bool vfg_simple_bind_output(uint64_t fg, uint64_t enc, uint64_t opts, uint64_t *code)
{
    *code = ofilter_bind_enc(((FilterGraph *)(uintptr_t)fg)->outputs[0], enc, (OutputFilterOptions *)(uintptr_t)opts);
    return true;
}

bool vfg_requested_threads(uint64_t opts, uint64_t *n)
{
    *n = ((OutputFilterOptions *)(uintptr_t)opts)->nb_threads;
    return true;
}

bool vfg_set_threads(uint64_t fg, uint64_t n)
{
    ((FilterGraphPriv *)(uintptr_t)fg)->nb_threads = n;
    return true;
}
