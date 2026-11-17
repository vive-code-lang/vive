/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg fftools/ffplay.c, copyright 2003 Fabrice Bellard. */

typedef struct FFplayAudioGraph {
    VideoState *is;
    const char *description;
    AVFilterContext *source, *sink;
    const AVDictionaryEntry *option;
    AVBPrint layout;
    char resample[512], arguments[256];
} FFplayAudioGraph;

#define GRAPH ((FFplayAudioGraph *)(uintptr_t)handle)

bool ffplay_af_free_graph(uint64_t handle) { avfilter_graph_free(&GRAPH->is->agraph); return true; }
bool ffplay_af_alloc_graph(uint64_t handle) { return (GRAPH->is->agraph = avfilter_graph_alloc()) != NULL; }
bool ffplay_af_graph_threads(uint64_t handle) { GRAPH->is->agraph->nb_threads = filter_nbthreads; return true; }
bool ffplay_af_print_begin(uint64_t handle) { av_bprint_init(&GRAPH->layout, 0, AV_BPRINT_SIZE_AUTOMATIC); return true; }

bool ffplay_af_next_option(uint64_t handle)
{
    GRAPH->option = av_dict_iterate(swr_opts, GRAPH->option);
    return GRAPH->option != NULL;
}

bool ffplay_af_append_option(uint64_t handle)
{
    av_strlcatf(GRAPH->resample, sizeof GRAPH->resample, "%s=%s:", GRAPH->option->key, GRAPH->option->value);
    return true;
}

bool ffplay_af_option_size(uint64_t handle, uint64_t *size) { *size = strlen(GRAPH->resample); return true; }
bool ffplay_af_terminate_options(uint64_t handle, uint64_t at) { GRAPH->resample[at] = '\0'; return true; }
bool ffplay_af_swr_options(uint64_t handle) { av_opt_set(GRAPH->is->agraph, "aresample_swr_opts", GRAPH->resample, 0); return true; }

bool ffplay_af_source_args(uint64_t handle)
{
    const struct AudioParams *p = &GRAPH->is->audio_filter_src;
    av_channel_layout_describe_bprint(&p->ch_layout, &GRAPH->layout);
    snprintf(GRAPH->arguments, sizeof GRAPH->arguments, "sample_rate=%d:sample_fmt=%s:time_base=1/%d:channel_layout=%s",
             p->freq, av_get_sample_fmt_name(p->fmt), p->freq, GRAPH->layout.str);
    return true;
}

bool ffplay_af_source_filter(uint64_t handle, uint64_t *code)
{
    *code = avfilter_graph_create_filter(&GRAPH->source, avfilter_get_by_name("abuffer"), "ffplay_abuffer",
                                         GRAPH->arguments, NULL, GRAPH->is->agraph);
    return true;
}

bool ffplay_af_sink_filter(uint64_t handle)
{
    GRAPH->sink = avfilter_graph_alloc_filter(GRAPH->is->agraph, avfilter_get_by_name("abuffersink"), "ffplay_abuffersink");
    return GRAPH->sink != NULL;
}

bool ffplay_af_sample_formats(uint64_t handle, uint64_t *code)
{
    *code = av_opt_set(GRAPH->sink, "sample_formats", "s16", AV_OPT_SEARCH_CHILDREN);
    return true;
}

bool ffplay_af_channel_layouts(uint64_t handle, uint64_t *code)
{
    *code = av_opt_set_array(GRAPH->sink, "channel_layouts", AV_OPT_SEARCH_CHILDREN, 0, 1,
                             AV_OPT_TYPE_CHLAYOUT, &GRAPH->is->audio_tgt.ch_layout);
    return true;
}

bool ffplay_af_sample_rates(uint64_t handle, uint64_t *code)
{
    *code = av_opt_set_array(GRAPH->sink, "samplerates", AV_OPT_SEARCH_CHILDREN, 0, 1,
                             AV_OPT_TYPE_INT, &GRAPH->is->audio_tgt.freq);
    return true;
}

bool ffplay_af_init_sink(uint64_t handle, uint64_t *code) { *code = avfilter_init_dict(GRAPH->sink, NULL); return true; }

bool ffplay_af_connect_graph(uint64_t handle, uint64_t *code)
{
    *code = configure_filtergraph(GRAPH->is->agraph, GRAPH->description, GRAPH->source, GRAPH->sink);
    return true;
}

bool ffplay_af_publish_graph(uint64_t handle)
{
    GRAPH->is->in_audio_filter = GRAPH->source;
    GRAPH->is->out_audio_filter = GRAPH->sink;
    return true;
}

bool ffplay_af_print_end(uint64_t handle) { av_bprint_finalize(&GRAPH->layout, NULL); return true; }
#undef GRAPH
