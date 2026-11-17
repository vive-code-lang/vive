/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native FFmpeg object and library operations for the checked filter graph. */

bool vfg_cfg_open(uint64_t path, uint64_t *code, uint64_t *io)
{
    AVIOContext *context = NULL;
    *code = avio_open2(&context, (const char *)(uintptr_t)path, AVIO_FLAG_READ, &int_cb, NULL);
    *io = (uintptr_t)context;
    return true;
}

bool vfg_cfg_size(uint64_t io, uint64_t *size)
{
    *size = avio_size((AVIOContext *)(uintptr_t)io);
    return true;
}

bool vfg_cfg_alloc(uint64_t size, uint64_t *data)
{
    *data = (uintptr_t)av_malloc(size);
    return true;
}

bool vfg_cfg_read(uint64_t io, uint64_t data, uint64_t size, uint64_t *code)
{
    *code = avio_read((AVIOContext *)(uintptr_t)io, (uint8_t *)(uintptr_t)data, (int)size);
    return true;
}

bool vfg_cfg_close(uint64_t io)
{
    avio_close((AVIOContext *)(uintptr_t)io);
    return true;
}

bool vfg_cfg_free(uint64_t handle)
{
    av_free((void *)(uintptr_t)handle);
    return true;
}

bool vfg_cfg_io_log(uint64_t logctx, uint64_t path, uint64_t event, uint64_t code)
{
    void *log = (void *)(uintptr_t)logctx;
    const char *file = (const char *)(uintptr_t)path;
    switch (event) {
    case 0: av_log(log, AV_LOG_ERROR, "Cannot open file '%s': %s\n", file, av_err2str((int)code)); break;
    case 1: av_log(log, AV_LOG_ERROR, "Cannot obtain size of file %s\n", file); break;
    default: av_log(log, AV_LOG_ERROR, "Error reading file %s\n", file);
    }
    return true;
}

bool vfg_cfg_set_option(uint64_t filter, uint64_t key, uint64_t value, uint64_t *code)
{
    *code = av_opt_set((AVFilterContext *)(uintptr_t)filter, (const char *)(uintptr_t)key,
                       (const char *)(uintptr_t)value, AV_OPT_SEARCH_CHILDREN);
    return true;
}

bool vfg_cfg_key_head(uint64_t key, uint64_t *slash, uint64_t *child)
{
    const char *k = (const char *)(uintptr_t)key;
    *slash = *k == '/';
    *child = (uintptr_t)(k + 1);
    return true;
}

bool vfg_cfg_find_option(uint64_t filter, uint64_t key, uint64_t *option)
{
    *option = (uintptr_t)av_opt_find((AVFilterContext *)(uintptr_t)filter, (const char *)(uintptr_t)key,
                                     NULL, 0, AV_OPT_SEARCH_CHILDREN);
    return true;
}

bool vfg_cfg_binary_option(uint64_t option, uint64_t *binary)
{
    *binary = ((const AVOption *)(uintptr_t)option)->type == AV_OPT_TYPE_BINARY;
    return true;
}

bool vfg_cfg_load_binary(uint64_t logctx, uint64_t path, uint64_t *code, uint64_t *data, uint64_t *size)
{
    uint8_t *payload = NULL;
    int length = 0;
    *code = read_binary((void *)(uintptr_t)logctx, (const char *)(uintptr_t)path, &payload, &length);
    *data = (uintptr_t)payload;
    *size = length;
    return true;
}

bool vfg_cfg_set_binary(uint64_t filter, uint64_t key, uint64_t data, uint64_t size, uint64_t *code)
{
    *code = av_opt_set_bin((AVFilterContext *)(uintptr_t)filter, (const char *)(uintptr_t)key,
                           (uint8_t *)(uintptr_t)data, size, AV_OPT_SEARCH_CHILDREN);
    return true;
}

bool vfg_cfg_load_text(uint64_t path, uint64_t *data)
{
    *data = (uintptr_t)read_file_to_string((const char *)(uintptr_t)path);
    return true;
}

bool vfg_cfg_option_log(uint64_t logctx, uint64_t filter, uint64_t key, uint64_t value, uint64_t load, uint64_t code)
{
    void *log = (void *)(uintptr_t)logctx;
    const char *k = (const char *)(uintptr_t)key;
    if (load)
        av_log(log, AV_LOG_ERROR, "Error loading value for option '%s' from file '%s'\n", k, (const char *)(uintptr_t)value);
    else
        av_log(log, AV_LOG_ERROR, "Error applying option '%s' to filter '%s': %s\n", k,
               ((AVFilterContext *)(uintptr_t)filter)->filter->name, av_err2str((int)code));
    return true;
}

bool vfg_cfg_chain_count(uint64_t seg, uint64_t *n)
{
    *n = ((AVFilterGraphSegment *)(uintptr_t)seg)->nb_chains;
    return true;
}

bool vfg_cfg_chain(uint64_t seg, uint64_t i, uint64_t *chain, uint64_t *count)
{
    AVFilterChain *ch = ((AVFilterGraphSegment *)(uintptr_t)seg)->chains[i];
    *chain = (uintptr_t)ch;
    *count = ch->nb_filters;
    return true;
}

bool vfg_cfg_params(uint64_t chain, uint64_t i, uint64_t *params)
{
    AVFilterParams *p = ((AVFilterChain *)(uintptr_t)chain)->filters[i];
    av_assert0(p->filter);
    *params = (uintptr_t)p;
    return true;
}

bool vfg_cfg_entry(uint64_t params, uint64_t previous, uint64_t *entry)
{
    *entry = (uintptr_t)av_dict_iterate(((AVFilterParams *)(uintptr_t)params)->opts,
                                        (const AVDictionaryEntry *)(uintptr_t)previous);
    return true;
}

bool vfg_cfg_apply_entry(uint64_t logctx, uint64_t params, uint64_t entry, uint64_t *code)
{
    AVFilterParams *p = (AVFilterParams *)(uintptr_t)params;
    const AVDictionaryEntry *e = (const AVDictionaryEntry *)(uintptr_t)entry;
    *code = filter_opt_apply((void *)(uintptr_t)logctx, p->filter, e->key, e->value);
    return true;
}

bool vfg_cfg_clear_dict(uint64_t params)
{
    av_dict_free(&((AVFilterParams *)(uintptr_t)params)->opts);
    return true;
}

bool vfg_cfg_segment(uint64_t graph, uint64_t desc, uint64_t *code, uint64_t *seg)
{
    AVFilterGraphSegment *p = NULL;
    *code = avfilter_graph_segment_parse((AVFilterGraph *)(uintptr_t)graph, (const char *)(uintptr_t)desc, 0, &p);
    *seg = (uintptr_t)p;
    return true;
}

bool vfg_cfg_create_filters(uint64_t seg, uint64_t *code)
{
    *code = avfilter_graph_segment_create_filters((AVFilterGraphSegment *)(uintptr_t)seg, 0);
    return true;
}

bool vfg_cfg_filter_count(uint64_t graph, uint64_t *n)
{
    *n = ((AVFilterGraph *)(uintptr_t)graph)->nb_filters;
    return true;
}

bool vfg_cfg_filter(uint64_t graph, uint64_t i, uint64_t *filter)
{
    *filter = (uintptr_t)((AVFilterGraph *)(uintptr_t)graph)->filters[i];
    return true;
}

bool vfg_cfg_uses_device(uint64_t filter, uint64_t *uses)
{
    *uses = !!(((AVFilterContext *)(uintptr_t)filter)->filter->flags & AVFILTER_FLAG_HWDEVICE);
    return true;
}

bool vfg_cfg_attach_device(uint64_t filter, uint64_t hw, uint64_t *attached)
{
    AVFilterContext *f = (AVFilterContext *)(uintptr_t)filter;
    f->hw_device_ctx = av_buffer_ref((AVBufferRef *)(uintptr_t)hw);
    *attached = !!f->hw_device_ctx;
    return true;
}

bool vfg_cfg_apply_options(uint64_t logctx, uint64_t seg, uint64_t *code)
{
    *code = graph_opts_apply((void *)(uintptr_t)logctx, (AVFilterGraphSegment *)(uintptr_t)seg);
    return true;
}

bool vfg_cfg_apply_segment(uint64_t seg, uint64_t inputs, uint64_t outputs, uint64_t *code)
{
    *code = avfilter_graph_segment_apply((AVFilterGraphSegment *)(uintptr_t)seg, 0,
                                         (AVFilterInOut **)(uintptr_t)inputs, (AVFilterInOut **)(uintptr_t)outputs);
    return true;
}

bool vfg_cfg_free_segment(uint64_t seg)
{
    AVFilterGraphSegment *p = (AVFilterGraphSegment *)(uintptr_t)seg;
    avfilter_graph_segment_free(&p);
    return true;
}

bool vfg_cfg_pads(uint64_t fg, uint64_t *inputs, uint64_t *outputs)
{
    FilterGraph *g = (FilterGraph *)(uintptr_t)fg;
    *inputs = g->nb_inputs;
    *outputs = g->nb_outputs;
    return true;
}

bool vfg_cfg_clear_pad(uint64_t fg, uint64_t i, uint64_t output)
{
    FilterGraph *g = (FilterGraph *)(uintptr_t)fg;
    if (output) g->outputs[i]->filter = NULL;
    else        g->inputs[i]->filter = NULL;
    return true;
}

bool vfg_cfg_free_graph(uint64_t thread)
{
    avfilter_graph_free(&((FilterGraphThread *)(uintptr_t)thread)->graph);
    return true;
}

bool vfg_cfg_filter_pads(uint64_t filter, uint64_t *inputs, uint64_t *outputs, uint64_t *metadata)
{
    AVFilterContext *f = (AVFilterContext *)(uintptr_t)filter;
    *inputs = f->nb_inputs;
    *outputs = f->nb_outputs;
    *metadata = !!(f->filter->flags & AVFILTER_FLAG_METADATA_ONLY);
    return true;
}

bool vfg_cfg_named_buffer(uint64_t filter, uint64_t audio, uint64_t *match)
{
    *match = !strcmp(((AVFilterContext *)(uintptr_t)filter)->filter->name, audio ? "abuffer" : "buffer");
    return true;
}

bool vfg_cfg_buffer_source(uint64_t filter, uint64_t *yes)
{
    *yes = filter_is_buffersrc((AVFilterContext *)(uintptr_t)filter);
    return true;
}

bool vfg_cfg_cleanup(uint64_t fg, uint64_t thread)
{
    cleanup_filtergraph((FilterGraph *)(uintptr_t)fg, (FilterGraphThread *)(uintptr_t)thread);
    return true;
}

bool vfg_cfg_new_graph(uint64_t thread, uint64_t *graph)
{
    FilterGraphThread *t = (FilterGraphThread *)(uintptr_t)thread;
    t->graph = avfilter_graph_alloc();
    *graph = (uintptr_t)t->graph;
    return true;
}

bool vfg_cfg_simple(uint64_t fg, uint64_t *yes)
{
    *yes = filtergraph_is_simple((FilterGraph *)(uintptr_t)fg);
    return true;
}

bool vfg_cfg_thread_options(uint64_t fg, uint64_t *named, uint64_t *count)
{
    *named = (uintptr_t)filter_nbthreads;
    *count = fgp_from_fg((FilterGraph *)(uintptr_t)fg)->nb_threads;
    return true;
}

bool vfg_cfg_threads_text(uint64_t graph, uint64_t named, uint64_t *code)
{
    *code = av_opt_set((AVFilterGraph *)(uintptr_t)graph, "threads", (const char *)(uintptr_t)named, 0);
    return true;
}

bool vfg_cfg_threads_count(uint64_t graph, uint64_t n, uint64_t *code)
{
    *code = av_opt_set_int((AVFilterGraph *)(uintptr_t)graph, "threads", n, 0);
    return true;
}

bool vfg_cfg_complex_threads(uint64_t graph)
{
    ((AVFilterGraph *)(uintptr_t)graph)->nb_threads = filter_complex_nbthreads;
    return true;
}

bool vfg_cfg_simple_options(uint64_t fg, uint64_t *sws, uint64_t *swr)
{
    OutputFilterPriv *o = ofp_from_ofilter(((FilterGraph *)(uintptr_t)fg)->outputs[0]);
    *sws = (uintptr_t)o->sws_opts;
    *swr = (uintptr_t)o->swr_opts;
    return true;
}

bool vfg_cfg_dict_size(uint64_t dict, uint64_t *n)
{
    *n = av_dict_count((AVDictionary *)(uintptr_t)dict);
    return true;
}

bool vfg_cfg_set_sws(uint64_t graph, uint64_t dict, uint64_t *code)
{
    *code = av_dict_get_string((AVDictionary *)(uintptr_t)dict, &((AVFilterGraph *)(uintptr_t)graph)->scale_sws_opts, '=', ':');
    return true;
}

bool vfg_cfg_dict_string(uint64_t dict, uint64_t *code, uint64_t *text)
{
    char *value = NULL;
    *code = av_dict_get_string((AVDictionary *)(uintptr_t)dict, &value, '=', ':');
    *text = (uintptr_t)value;
    return true;
}

bool vfg_cfg_set_swr(uint64_t graph, uint64_t text)
{
    av_opt_set((AVFilterGraph *)(uintptr_t)graph, "aresample_swr_opts", (const char *)(uintptr_t)text, 0);
    return true;
}

bool vfg_cfg_buffer_limit(uint64_t *value)
{
    *value = filter_buffered_frames;
    return true;
}

bool vfg_cfg_set_buffer_limit(uint64_t graph, uint64_t limit, uint64_t *code)
{
    *code = av_opt_set_int((AVFilterGraph *)(uintptr_t)graph, "max_buffered_frames", limit, 0);
    return true;
}

bool vfg_cfg_parse(uint64_t fg, uint64_t graph, uint64_t *code, uint64_t *inputs, uint64_t *outputs)
{
    FilterGraph *g = (FilterGraph *)(uintptr_t)fg;
    AVFilterInOut *in = NULL, *out = NULL;
    *code = graph_parse(g, (AVFilterGraph *)(uintptr_t)graph, g->graph_desc, &in, &out, hw_device_for_filter());
    *inputs = (uintptr_t)in;
    *outputs = (uintptr_t)out;
    return true;
}

bool vfg_cfg_pad_next(uint64_t pad, uint64_t *next)
{
    *next = (uintptr_t)((AVFilterInOut *)(uintptr_t)pad)->next;
    return true;
}

bool vfg_cfg_configure_pad(uint64_t fg, uint64_t graph, uint64_t i, uint64_t pad, uint64_t output, uint64_t *code)
{
    FilterGraph *g = (FilterGraph *)(uintptr_t)fg;
    AVFilterGraph *avgraph = (AVFilterGraph *)(uintptr_t)graph;
    AVFilterInOut *p = (AVFilterInOut *)(uintptr_t)pad;
    *code = output ? configure_output_filter(fgp_from_fg(g), avgraph, g->outputs[i], p) :
                     configure_input_filter(g, avgraph, g->inputs[i], p);
    return true;
}

bool vfg_cfg_free_pads(uint64_t pads)
{
    AVFilterInOut *p = (AVFilterInOut *)(uintptr_t)pads;
    avfilter_inout_free(&p);
    return true;
}

bool vfg_cfg_disable_conversion(uint64_t fg, uint64_t *disabled)
{
    *disabled = fgp_from_fg((FilterGraph *)(uintptr_t)fg)->disable_conversions;
    return true;
}

bool vfg_cfg_no_convert(uint64_t graph)
{
    avfilter_graph_set_auto_convert((AVFilterGraph *)(uintptr_t)graph, AVFILTER_AUTO_CONVERT_NONE);
    return true;
}

bool vfg_cfg_link_graph(uint64_t graph, uint64_t *code)
{
    *code = avfilter_graph_config((AVFilterGraph *)(uintptr_t)graph, NULL);
    return true;
}

bool vfg_cfg_remember_meta(uint64_t fg, uint64_t graph)
{
    fgp_from_fg((FilterGraph *)(uintptr_t)fg)->is_meta = graph_is_meta((AVFilterGraph *)(uintptr_t)graph);
    return true;
}

bool vfg_cfg_out_format(uint64_t fg, uint64_t i, uint64_t *output, uint64_t *locked)
{
    OutputFilterPriv *o = ofp_from_ofilter(((FilterGraph *)(uintptr_t)fg)->outputs[i]);
    AVFilterContext *sink = o->ofilter.filter;
    o->format = av_buffersink_get_format(sink);
    o->width = av_buffersink_get_w(sink);
    o->height = av_buffersink_get_h(sink);
    o->color_space = av_buffersink_get_colorspace(sink);
    o->color_range = av_buffersink_get_color_range(sink);
    o->alpha_mode = av_buffersink_get_alpha_mode(sink);
    *output = (uintptr_t)o;
    *locked = o->tb_out_locked;
    return true;
}

bool vfg_cfg_rates(uint64_t output, uint64_t *old_num, uint64_t *old_den, uint64_t *num, uint64_t *den)
{
    OutputFilterPriv *o = (OutputFilterPriv *)(uintptr_t)output;
    AVRational fr = av_buffersink_get_frame_rate(o->ofilter.filter);
    *old_num = o->fps.framerate.num;
    *old_den = o->fps.framerate.den;
    *num = fr.num;
    *den = fr.den;
    return true;
}

bool vfg_cfg_rate(uint64_t output, uint64_t num, uint64_t den)
{
    ((OutputFilterPriv *)(uintptr_t)output)->fps.framerate = (AVRational){(int)num, (int)den};
    return true;
}

bool vfg_cfg_timebase(uint64_t output)
{
    OutputFilterPriv *o = (OutputFilterPriv *)(uintptr_t)output;
    o->tb_out = av_buffersink_get_time_base(o->ofilter.filter);
    return true;
}

bool vfg_cfg_out_layout(uint64_t output, uint64_t *code)
{
    OutputFilterPriv *o = (OutputFilterPriv *)(uintptr_t)output;
    AVFilterContext *sink = o->ofilter.filter;
    o->sample_aspect_ratio = av_buffersink_get_sample_aspect_ratio(sink);
    o->sample_rate = av_buffersink_get_sample_rate(sink);
    av_channel_layout_uninit(&o->ch_layout);
    *code = av_buffersink_get_ch_layout(sink, &o->ch_layout);
    return true;
}

bool vfg_cfg_side_data(uint64_t output, uint64_t *array, uint64_t *count)
{
    int n = 0;
    *array = (uintptr_t)av_buffersink_get_side_data(((OutputFilterPriv *)(uintptr_t)output)->ofilter.filter, &n);
    *count = n;
    return true;
}

bool vfg_cfg_copy_side(uint64_t output, uint64_t array, uint64_t i, uint64_t *code)
{
    OutputFilterPriv *o = (OutputFilterPriv *)(uintptr_t)output;
    const AVFrameSideData *const *items = (const AVFrameSideData *const *)(uintptr_t)array;
    *code = av_frame_side_data_clone(&o->side_data, &o->nb_side_data, items[i], AV_FRAME_SIDE_DATA_FLAG_REPLACE);
    return true;
}

bool vfg_cfg_clear_side(uint64_t output)
{
    OutputFilterPriv *o = (OutputFilterPriv *)(uintptr_t)output;
    av_frame_side_data_free(&o->side_data, &o->nb_side_data);
    return true;
}

bool vfg_cfg_input(uint64_t fg, uint64_t i, uint64_t *input)
{
    *input = (uintptr_t)((FilterGraph *)(uintptr_t)fg)->inputs[i];
    return true;
}

bool vfg_cfg_read_fifo(uint64_t input, uint64_t *code, uint64_t *frame)
{
    InputFilterPriv *p = ifp_from_ifilter((InputFilter *)(uintptr_t)input);
    AVFrame *f = NULL;
    *code = av_fifo_read(p->frame_queue, &f, 1);
    *frame = (uintptr_t)f;
    return true;
}

bool vfg_cfg_input_kind(uint64_t input, uint64_t *type, uint64_t *applied)
{
    InputFilterPriv *p = ifp_from_ifilter((InputFilter *)(uintptr_t)input);
    *type = p->type_src;
    *applied = p->displaymatrix_applied;
    return true;
}

bool vfg_cfg_replay_sub(uint64_t input, uint64_t frame, uint64_t thread)
{
    sub2video_frame((InputFilter *)(uintptr_t)input, (AVFrame *)(uintptr_t)frame,
                    !((FilterGraphThread *)(uintptr_t)thread)->graph);
    return true;
}

bool vfg_cfg_drop_matrix(uint64_t frame)
{
    av_frame_remove_side_data((AVFrame *)(uintptr_t)frame, AV_FRAME_DATA_DISPLAYMATRIX);
    return true;
}

bool vfg_cfg_push(uint64_t input, uint64_t frame, uint64_t *code)
{
    *code = av_buffersrc_add_frame(((InputFilter *)(uintptr_t)input)->filter, (AVFrame *)(uintptr_t)frame);
    return true;
}

bool vfg_cfg_free_frame(uint64_t frame)
{
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    av_frame_free(&f);
    return true;
}

bool vfg_cfg_eof(uint64_t thread, uint64_t i, uint64_t *closed)
{
    *closed = ((FilterGraphThread *)(uintptr_t)thread)->eof_in[i];
    return true;
}

bool vfg_cfg_oldest(uint64_t graph, uint64_t *code)
{
    *code = avfilter_graph_request_oldest((AVFilterGraph *)(uintptr_t)graph);
    return true;
}
