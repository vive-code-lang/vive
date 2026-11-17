/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define VGD_GRAPH(x) VGD_P(AVFilterGraph, x)
#define VGD_FILTER(x) VGD_P(AVFilterContext, x)
#define VGD_LINK(x) VGD_P(AVFilterLink, x)
#define VGD_MERGER(x) VGD_P(const AVFilterFormatsMerger, x)
#define VGD_JOB(x) VGD_P(VGDQuery, x)

bool vgd_filter_count(uint64_t g, uint64_t *count)
{ *count = VGD_GRAPH(g)->nb_filters; return true; }
bool vgd_filter_at(uint64_t g, uint64_t i, uint64_t *out)
{ *out = VGD_W(VGD_GRAPH(g)->filters[i]); return true; }
bool vgd_pad_count(uint64_t raw, uint64_t side, uint64_t *n)
{
    AVFilterContext *f = VGD_FILTER(raw);
    *n = side ? f->nb_outputs : f->nb_inputs;
    return true;
}
bool vgd_link_at(uint64_t raw, uint64_t side, uint64_t i, uint64_t *link)
{
    AVFilterContext *f = VGD_FILTER(raw);
    *link = VGD_W((side ? f->outputs : f->inputs)[i]);
    return true;
}
bool vgd_media_type(uint64_t l, uint64_t *media)
{ *media = VGD_LINK(l)->type; return true; }
static AVFilterFormatsConfig *vgd_config(uint64_t l, uint64_t side)
{ return side ? &VGD_LINK(l)->incfg : &VGD_LINK(l)->outcfg; }
bool vgd_slot_mask(uint64_t l, uint64_t side, uint64_t *mask)
{
    const AVFilterFormatsConfig *cfg = vgd_config(l, side);
    *mask = (!!cfg->formats) | (!!cfg->samplerates << 1) | (!!cfg->channel_layouts << 2)
          | (!!cfg->color_spaces << 3) | (!!cfg->color_ranges << 4) | (!!cfg->alpha_modes << 5);
    return true;
}

bool vgd_query_one(uint64_t f, uint64_t *code)
{ *code = fffilter(VGD_FILTER(f)->filter)->formats.query_func(VGD_FILTER(f)); return true; }
bool vgd_config_array(uint64_t raw, uint64_t side, uint64_t n, uint64_t *ready)
{
    VGDCallbackArgs *a = VGD_P(VGDCallbackArgs, raw);
    if (n > FF_ARRAY_ELEMS(a->local[side])) {
        a->dynamic[side] = av_malloc_array(n, sizeof(*a->dynamic[side]));
        a->args[side] = a->dynamic[side];
    } else {
        a->args[side] = n ? a->local[side] : NULL;
    }
    *ready = !n || a->args[side] != NULL;
    return true;
}
bool vgd_config_element(uint64_t raw, uint64_t side, uint64_t i, uint64_t l)
{ VGD_P(VGDCallbackArgs, raw)->args[side][i] = vgd_config(l, side); return true; }
bool vgd_query_two(uint64_t f, uint64_t raw, uint64_t *code)
{
    VGDCallbackArgs *a = VGD_P(VGDCallbackArgs, raw);
    *code = fffilter(VGD_FILTER(f)->filter)->formats.query_func2(VGD_FILTER(f), a->args[0], a->args[1]);
    return true;
}
bool vgd_free_arrays(uint64_t raw)
{
    VGDCallbackArgs *a = VGD_P(VGDCallbackArgs, raw);
    av_freep(&a->dynamic[0]);
    av_freep(&a->dynamic[1]);
    return true;
}
bool vgd_check_slot(uint64_t f, uint64_t l, uint64_t side, uint64_t which, uint64_t *code)
{
    AVFilterFormatsConfig *cfg = vgd_config(l, side);
    if (VGD_LINK(l)->type == AVMEDIA_TYPE_VIDEO) {
        switch (which) {
        case 0: *code = ff_formats_check_pixel_formats(VGD_FILTER(f), cfg->formats); break;
        case 1: *code = ff_formats_check_color_spaces(VGD_FILTER(f), cfg->color_spaces); break;
        case 2: *code = ff_formats_check_color_ranges(VGD_FILTER(f), cfg->color_ranges); break;
        default: *code = ff_formats_check_alpha_modes(VGD_FILTER(f), cfg->alpha_modes); break;
        }
    } else {
        av_assert0(VGD_LINK(l)->type == AVMEDIA_TYPE_AUDIO);
        switch (which) {
        case 0: *code = ff_formats_check_sample_formats(VGD_FILTER(f), cfg->formats); break;
        case 1: *code = ff_formats_check_sample_rates(VGD_FILTER(f), cfg->samplerates); break;
        default: *code = ff_formats_check_channel_layouts(VGD_FILTER(f), cfg->channel_layouts); break;
        }
    }
    return true;
}
bool vgd_query_error(uint64_t f, uint64_t code)
{
    AVFilterContext *ctx = VGD_FILTER(f);
    av_log(ctx, AV_LOG_ERROR, "Query format failed for '%s': %s\n", ctx->name, av_err2str((int)code));
    return true;
}
bool vgd_defaults(uint64_t f, uint64_t *code)
{ *code = ff_default_query_formats(VGD_FILTER(f)); return true; }
bool vgd_query(uint64_t f, uint64_t *code)
{ *code = filter_query_formats(VGD_FILTER(f)); return true; }
bool vgd_debug_filter(uint64_t job, uint64_t f)
{ print_filter_formats(VGD_JOB(job)->log, AV_LOG_DEBUG, VGD_FILTER(f)); return true; }

bool vgd_merger_count(uint64_t l, uint64_t *n)
{
    const AVFilterNegotiation *neg = ff_filter_get_negotiation(VGD_LINK(l));
    av_assert0(neg);
    *n = neg->nb_mergers;
    return true;
}
bool vgd_merger_at(uint64_t l, uint64_t index, uint64_t *out)
{ *out = VGD_W(&ff_filter_get_negotiation(VGD_LINK(l))->mergers[index]); return true; }
bool vgd_lists(uint64_t l, uint64_t merger, uint64_t *a, uint64_t *b)
{
    size_t off = VGD_MERGER(merger)->offset;
    *a = VGD_W(FF_FIELD_AT(void *, off, VGD_LINK(l)->incfg));
    *b = VGD_W(FF_FIELD_AT(void *, off, VGD_LINK(l)->outcfg));
    return true;
}
bool vgd_preview(uint64_t m, uint64_t a, uint64_t b, uint64_t *code)
{ *code = VGD_MERGER(m)->can_merge(VGD_P(void, a), VGD_P(void, b)); return true; }
bool vgd_merge_lists(uint64_t m, uint64_t a, uint64_t b, uint64_t *code)
{ *code = VGD_MERGER(m)->merge(VGD_P(void, a), VGD_P(void, b)); return true; }
bool vgd_same_converter(uint64_t job, uint64_t i, uint64_t m, uint64_t *yes)
{ *yes = !strcmp(VGD_JOB(job)->names[i], VGD_MERGER(m)->conversion_filter); return true; }
bool vgd_record_converter(uint64_t job, uint64_t i, uint64_t m)
{
    VGDQuery *q = VGD_JOB(job);
    const AVFilterFormatsMerger *merger = VGD_MERGER(m);
    av_assert1(i < FF_ARRAY_ELEMS(q->names));
    q->names[i] = merger->conversion_filter;
    q->options[i] = merger->conversion_opts_offset
        ? FF_FIELD_AT(char *, merger->conversion_opts_offset, *q->graph) : NULL;
    return true;
}
bool vgd_record_merger(uint64_t job, uint64_t i, uint64_t m)
{
    av_assert1(i < FF_ARRAY_ELEMS(VGD_JOB(job)->reasons));
    VGD_JOB(job)->reasons[i] = VGD_MERGER(m);
    return true;
}
bool vgd_auto_disabled(uint64_t g, uint64_t *out)
{ *out = fffiltergraph(VGD_GRAPH(g))->disable_auto_convert; return true; }
bool vgd_conversion_filter(uint64_t job, uint64_t i, uint64_t *out)
{ *out = VGD_W(avfilter_get_by_name(VGD_JOB(job)->names[i])); return true; }
bool vgd_rejected(uint64_t job, uint64_t l, uint64_t n, uint64_t reason, uint64_t i)
{
    VGDQuery *q = VGD_JOB(job);
    AVFilterLink *link = VGD_LINK(l);
    if (reason)
        av_log(q->log, AV_LOG_ERROR, "'%s' filter not present, cannot convert formats.\n", q->names[i]);
    else
        av_log(q->log, AV_LOG_ERROR, "The filters '%s' and '%s' do not have a common format "
               "and automatic conversion is disabled.\n", link->src->name, link->dst->name);
    print_link_formats(q->log, AV_LOG_ERROR, link, q->reasons, n);
    return true;
}
bool vgd_create_converter(uint64_t job, uint64_t i, uint64_t f, uint64_t seq, uint64_t *ctx, uint64_t *code)
{
    VGDQuery *q = VGD_JOB(job);
    char name[30];
    snprintf(name, sizeof(name), "auto_%s_%d", q->names[i], (int)seq);
    *code = avfilter_graph_create_filter(&q->converters[i], VGD_P(const AVFilter, f),
                                         name, q->options[i], NULL, q->graph);
    *ctx = VGD_W(q->converters[i]);
    return true;
}
bool vgd_insert_converter(uint64_t l, uint64_t ctx, uint64_t *code)
{ *code = avfilter_insert_filter(VGD_LINK(l), VGD_FILTER(ctx), 0, 0); return true; }
bool vgd_converter_at(uint64_t job, uint64_t i, uint64_t *out)
{ *out = VGD_W(VGD_JOB(job)->converters[i]); return true; }
bool vgd_validate_refs(uint64_t f)
{
    AVFilterContext *ctx = VGD_FILTER(f);
    AVFilterLink *in = ctx->inputs[0], *out = ctx->outputs[0];
#define VGD_REFERENCED(field) do {                                              \
    av_assert0(in->incfg.field->refcount > 0 && in->outcfg.field->refcount > 0); \
    av_assert0(out->incfg.field->refcount > 0 && out->outcfg.field->refcount > 0); \
} while (0)
    VGD_REFERENCED(formats);
    if (out->type == AVMEDIA_TYPE_VIDEO) {
        VGD_REFERENCED(color_spaces); VGD_REFERENCED(color_ranges); VGD_REFERENCED(alpha_modes);
    } else if (out->type == AVMEDIA_TYPE_AUDIO) {
        VGD_REFERENCED(samplerates); VGD_REFERENCED(channel_layouts);
    }
#undef VGD_REFERENCED
    return true;
}
bool vgd_impossible(uint64_t job, uint64_t l, uint64_t f, uint64_t m)
{
    VGDQuery *q = VGD_JOB(job);
    AVFilterLink *link = VGD_LINK(l);
    const AVFilterFormatsMerger *merger = VGD_MERGER(m);
    av_log(q->log, AV_LOG_ERROR, "Impossible to convert between the formats supported by the filter "
           "'%s' and the filter '%s'\n", link->src->name, link->dst->name);
    print_link_formats(q->log, AV_LOG_ERROR, VGD_FILTER(f)->inputs[0], &merger, 1);
    print_link_formats(q->log, AV_LOG_ERROR, VGD_FILTER(f)->outputs[0], &merger, 1);
    return true;
}
bool vgd_summary(uint64_t job, uint64_t q, uint64_t m, uint64_t a, uint64_t d)
{
    av_log(VGD_JOB(job)->graph, AV_LOG_DEBUG, "query_formats: %d queried, %d merged, %d already done, %d delayed\n",
           (int)q, (int)m, (int)a, (int)d);
    return true;
}
bool vgd_stuck_begin(uint64_t job)
{ av_bprint_init(&VGD_JOB(job)->unresolved, 0, AV_BPRINT_SIZE_AUTOMATIC); return true; }
bool vgd_stuck_name(uint64_t job, uint64_t f)
{
    AVBPrint *bp = &VGD_JOB(job)->unresolved;
    av_bprintf(bp, "%s%s", bp->len ? ", " : "", VGD_FILTER(f)->name);
    return true;
}
bool vgd_stuck_end(uint64_t job)
{
    VGDQuery *q = VGD_JOB(job);
    av_log(q->graph, AV_LOG_ERROR, "The following filters could not choose their formats: %s\n"
           "Consider inserting the (a)format filter near their input or output.\n", q->unresolved.str);
    return true;
}

bool vgd_endpoint(uint64_t l, uint64_t side, uint64_t *ctx)
{ *ctx = VGD_W(side ? VGD_LINK(l)->dst : VGD_LINK(l)->src); return true; }
bool vgd_missing(uint64_t log, uint64_t raw, uint64_t side, uint64_t i)
{
    AVFilterContext *f = VGD_FILTER(raw);
    const AVFilterPad *pad = (side ? f->output_pads : f->input_pads) + i;
    av_log(VGD_P(void, log), AV_LOG_ERROR, "%s pad \"%s\" with type %s of the filter instance \"%s\" of %s not connected to any %s\n",
           side ? "Output" : "Input", pad->name, av_get_media_type_string(pad->type), f->name, f->filter->name,
           side ? "destination" : "source");
    return true;
}
bool vgd_configure_sink(uint64_t f, uint64_t *code)
{ *code = ff_filter_config_links(VGD_FILTER(f)); return true; }
bool vgd_check_image(uint64_t f, uint64_t l, uint64_t *code)
{
    AVFilterLink *link = VGD_LINK(l);
    *code = av_image_check_size2(link->w, link->h, INT64_MAX, link->format, 0, VGD_FILTER(f));
    return true;
}
bool vgd_age(uint64_t l, uint64_t index)
{ ff_link_internal(VGD_LINK(l))->age_index = index; return true; }
bool vgd_sink_array(uint64_t count, uint64_t *array)
{ *array = VGD_W(av_calloc(count, sizeof(FilterLinkInternal *))); return true; }
bool vgd_sink_entry(uint64_t array, uint64_t index, uint64_t l)
{ VGD_P(FilterLinkInternal *, array)[index] = ff_link_internal(VGD_LINK(l)); return true; }
bool vgd_publish_sinks(uint64_t g, uint64_t array, uint64_t count)
{
    FFFilterGraph *graph = fffiltergraph(VGD_GRAPH(g));
    graph->sink_links = VGD_P(FilterLinkInternal *, array);
    graph->sink_links_count = count;
    return true;
}
bool vgd_buffer_limit(uint64_t g, uint64_t *limit)
{ *limit = VGD_GRAPH(g)->max_buffered_frames; return true; }
bool vgd_set_limit(uint64_t g, uint64_t limit)
{ fffiltergraph(VGD_GRAPH(g))->frame_queues.max_queued = limit; return true; }
bool vgd_query_round(uint64_t g, uint64_t l, uint64_t *code)
{ *code = query_formats(VGD_GRAPH(g), VGD_P(void, l)); return true; }
bool vgd_unfinished(uint64_t g)
{ av_log(VGD_GRAPH(g), AV_LOG_DEBUG, "query_formats not finished\n"); return true; }
bool vgd_reduce(uint64_t g, uint64_t *code)
{ *code = reduce_formats(VGD_GRAPH(g)); return true; }
bool vgd_swap_formats(uint64_t g)
{ swap_sample_fmts(VGD_GRAPH(g)); return true; }
bool vgd_swap_rates(uint64_t g)
{ swap_samplerates(VGD_GRAPH(g)); return true; }
bool vgd_swap_layouts(uint64_t g)
{ swap_channel_layouts(VGD_GRAPH(g)); return true; }
bool vgd_pick(uint64_t g, uint64_t *code)
{ *code = pick_formats(VGD_GRAPH(g)); return true; }
