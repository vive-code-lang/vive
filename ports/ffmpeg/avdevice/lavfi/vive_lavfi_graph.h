/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_lavfi.h>

typedef struct LavfiOpen {
    AVFormatContext *format;
    LavfiContext *state;
    const AVFilter *video_sink, *audio_sink;
    AVFilterInOut *inputs, *outputs;
} LavfiOpen;

static LavfiOpen *opening(uint64_t ref) { return (void *)(uintptr_t)ref; }
static AVFilterInOut *pad(uint64_t ref) { return (void *)(uintptr_t)ref; }

bool ff_vive_lavfi_options(uint64_t ref, uint64_t *file, uint64_t *text)
{
    LavfiContext *s = opening(ref)->state;
    *file = s->graph_filename != NULL; *text = s->graph_str != NULL;
    return true;
}

bool ff_vive_lavfi_load_file(uint64_t ref, uint64_t *status)
{
    LavfiOpen *j = opening(ref);
    AVDictionary *options = NULL;
    AVIOContext *io = NULL;
    AVBPrint text;
    int ret = 0;
    if (j->format->protocol_whitelist)
        ret = av_dict_set(&options, "protocol_whitelist", j->format->protocol_whitelist, 0);
    if (ret >= 0)
        ret = avio_open2(&io, j->state->graph_filename, AVIO_FLAG_READ, &j->format->interrupt_callback, &options);
    av_dict_free(&options);
    if (ret >= 0) {
        av_bprint_init(&text, 0, AV_BPRINT_SIZE_UNLIMITED);
        ret = avio_read_to_bprint(io, &text, INT_MAX);
        avio_closep(&io);
        if (ret) av_bprint_finalize(&text, NULL);
        else ret = av_bprint_finalize(&text, &j->state->graph_str);
    }
    *status = ret;
    return true;
}

bool ff_vive_lavfi_url_text(uint64_t ref)
{
    LavfiOpen *j = opening(ref);
    j->state->graph_str = av_strdup(j->format->url);
    return true;
}

bool ff_vive_lavfi_allocate(uint64_t ref, uint64_t *present)
{
    LavfiOpen *j = opening(ref);
    j->state->graph = avfilter_graph_alloc();
    *present = j->state->graph != NULL;
    return true;
}

bool ff_vive_lavfi_parse(uint64_t ref, uint64_t *ret, uint64_t *inputs, uint64_t *outputs)
{
    LavfiOpen *j = opening(ref);
    *ret = avfilter_graph_parse_ptr(j->state->graph, j->state->graph_str, &j->inputs, &j->outputs, j->format);
    *inputs = (uintptr_t)j->inputs; *outputs = (uintptr_t)j->outputs;
    return true;
}

bool ff_vive_lavfi_next_link(uint64_t link, uint64_t *next)
{
    *next = (uintptr_t)pad(link)->next;
    return true;
}

bool ff_vive_lavfi_maps(uint64_t ref, uint64_t count, uint64_t *present)
{
    LavfiContext *s = opening(ref)->state;
    size_t bytes = count * sizeof(int);
    s->nb_sinks = count;
    s->sink_stream_map = av_malloc(bytes);
    s->sink_eof = av_mallocz(bytes);
    s->stream_sink_map = av_malloc(bytes);
    s->sink_stream_subcc_map = av_malloc(bytes);
    *present = s->sink_stream_map && s->sink_eof && s->stream_sink_map && s->sink_stream_subcc_map;
    if (*present) memset(s->stream_sink_map, -1, bytes);
    return true;
}

bool ff_vive_lavfi_map_label(uint64_t ref, uint64_t link, uint64_t sink, uint64_t count, uint64_t *ret)
{
    LavfiOpen *j = opening(ref);
    const char *name = pad(link)->name;
    uint64_t index, cc, problem;
    *ret = AVERROR(EINVAL);
    if (!name) {
        av_log(j->format, AV_LOG_ERROR, "Missing %d outpad name\n", (int)sink);
        return true;
    }
    if (!vive_lavfi_label((const uint8_t *)name, strlen(name), count, &index, &cc, &problem))
        return false;
    if (problem == 1) av_log(j->format, AV_LOG_ERROR, "Invalid outpad name '%s'\n", name);
    else if (problem == 2) av_log(j->format, AV_LOG_ERROR, "Invalid outpad suffix '%s'\n", name);
    else if (problem == 3) av_log(j->format, AV_LOG_ERROR, "Invalid index was specified in output '%s', must be a non-negative value < %d\n", name, (int)count);
    else if (j->state->stream_sink_map[index] != -1)
        av_log(j->format, AV_LOG_ERROR, "An output with stream index %d was already specified\n", (int)index);
    else {
        j->state->sink_stream_map[sink] = index;
        j->state->stream_sink_map[index] = sink;
        j->state->sink_stream_subcc_map[sink] = cc;
        *ret = 0;
    }
    return true;
}

bool ff_vive_lavfi_new_stream(uint64_t ref, uint64_t index, uint64_t *present)
{
    AVStream *st = avformat_new_stream(opening(ref)->format, NULL);
    *present = st != NULL;
    if (st) st->id = index;
    return true;
}

bool ff_vive_lavfi_sink_array(uint64_t ref, uint64_t count, uint64_t *present)
{
    LavfiContext *s = opening(ref)->state;
    s->sinks = av_malloc_array(count, sizeof(*s->sinks));
    *present = s->sinks != NULL;
    return true;
}

bool ff_vive_lavfi_kind(uint64_t link, uint64_t *type)
{
    AVFilterInOut *p = pad(link);
    *type = avfilter_pad_get_type(p->filter_ctx->output_pads, p->pad_idx);
    return true;
}

bool ff_vive_lavfi_installed(uint64_t ref, uint64_t type, uint64_t *yes)
{
    LavfiOpen *j = opening(ref);
    *yes = (type ? j->audio_sink : j->video_sink) != NULL;
    return true;
}

bool ff_vive_lavfi_video_sink(uint64_t ref, uint64_t link, uint64_t *status, uint64_t *sink)
{
    LavfiOpen *j = opening(ref); AVFilterContext *ctx = NULL;
    *status = avfilter_graph_create_filter(&ctx, j->video_sink, pad(link)->name, NULL, NULL, j->state->graph);
    *sink = (uintptr_t)ctx;
    return true;
}

bool ff_vive_lavfi_audio_sink(uint64_t ref, uint64_t link, uint64_t *sink)
{
    LavfiOpen *j = opening(ref);
    *sink = (uintptr_t)avfilter_graph_alloc_filter(j->state->graph, j->audio_sink, pad(link)->name);
    return true;
}

bool ff_vive_lavfi_packed_samples(uint64_t sink, uint64_t *status)
{
    static const enum AVSampleFormat formats[] = {AV_SAMPLE_FMT_U8, AV_SAMPLE_FMT_S16, AV_SAMPLE_FMT_S32,
                                                  AV_SAMPLE_FMT_FLT, AV_SAMPLE_FMT_DBL};
    *status = av_opt_set_array((void *)(uintptr_t)sink, "sample_formats", AV_OPT_SEARCH_CHILDREN, 0,
                               FF_ARRAY_ELEMS(formats), AV_OPT_TYPE_SAMPLE_FMT, formats);
    return true;
}

bool ff_vive_lavfi_initialize_sink(uint64_t sink, uint64_t *status)
{
    *status = avfilter_init_dict((void *)(uintptr_t)sink, NULL);
    return true;
}

bool ff_vive_lavfi_connect(uint64_t ref, uint64_t index, uint64_t link, uint64_t sink, uint64_t *status)
{
    LavfiOpen *j = opening(ref); AVFilterInOut *p = pad(link);
    j->state->sinks[index] = (void *)(uintptr_t)sink;
    *status = avfilter_link(p->filter_ctx, p->pad_idx, j->state->sinks[index], 0);
    return true;
}

bool ff_vive_lavfi_configure(uint64_t ref, uint64_t *status)
{
    LavfiOpen *j = opening(ref);
    *status = avfilter_graph_config(j->state->graph, j->format);
    return true;
}

bool ff_vive_lavfi_dump(uint64_t ref, uint64_t *status)
{
    LavfiOpen *j = opening(ref);
    *status = 0;
    if (j->state->dump_graph) {
        char *dump = avfilter_graph_dump(j->state->graph, j->state->dump_graph);
        if (!dump) *status = AVERROR(ENOMEM);
        else { fputs(dump, stderr); fflush(stderr); av_free(dump); }
    }
    return true;
}

static AVFilterContext *stream_sink(LavfiOpen *j, uint64_t index)
{
    return j->state->sinks[j->state->stream_sink_map[index]];
}

bool ff_vive_lavfi_stream_info(uint64_t ref, uint64_t index, uint64_t *media)
{
    LavfiOpen *j = opening(ref); AVStream *st = j->format->streams[index];
    AVFilterContext *sink = stream_sink(j, index);
    AVRational tb = av_buffersink_get_time_base(sink);
    avpriv_set_pts_info(st, 64, tb.num, tb.den);
    *media = st->codecpar->codec_type = av_buffersink_get_type(sink);
    return true;
}

bool ff_vive_lavfi_video_info(uint64_t ref, uint64_t index)
{
    LavfiOpen *j = opening(ref); AVStream *st = j->format->streams[index];
    AVFilterContext *sink = stream_sink(j, index); AVCodecParameters *par = st->codecpar;
    AVRational rate = av_buffersink_get_frame_rate(sink);
    par->codec_id = AV_CODEC_ID_WRAPPED_AVFRAME;
    par->format = av_buffersink_get_format(sink);
    par->width = av_buffersink_get_w(sink); par->height = av_buffersink_get_h(sink);
    j->format->probesize = FFMAX(j->format->probesize, sizeof(AVFrame) * 30);
    st->sample_aspect_ratio = par->sample_aspect_ratio = av_buffersink_get_sample_aspect_ratio(sink);
    if (rate.num > 0 && rate.den > 0) st->avg_frame_rate = st->r_frame_rate = rate;
    return true;
}

bool ff_vive_lavfi_audio_info(uint64_t ref, uint64_t index, uint64_t *status)
{
    LavfiOpen *j = opening(ref); AVCodecParameters *par = j->format->streams[index]->codecpar;
    AVFilterContext *sink = stream_sink(j, index);
    par->sample_rate = av_buffersink_get_sample_rate(sink);
    int ret = av_buffersink_get_ch_layout(sink, &par->ch_layout);
    if (ret >= 0) {
        par->format = av_buffersink_get_format(sink);
        par->codec_id = av_get_pcm_codec(par->format, -1);
        if (par->codec_id == AV_CODEC_ID_NONE)
            av_log(j->format, AV_LOG_ERROR, "Could not find PCM codec for sample format %s.\n", av_get_sample_fmt_name(par->format));
    }
    *status = ret;
    return true;
}

bool ff_vive_lavfi_caption_map(uint64_t ref, uint64_t index, uint64_t *enabled)
{
    LavfiOpen *j = opening(ref);
    *enabled = j->state->sink_stream_subcc_map[j->state->stream_sink_map[index]] != 0;
    return true;
}

bool ff_vive_lavfi_caption_stream(uint64_t ref, uint64_t index, uint64_t enabled, uint64_t *status)
{
    LavfiOpen *j = opening(ref);
    int sink = j->state->stream_sink_map[index];
    j->state->sink_stream_subcc_map[sink] = enabled ? j->format->nb_streams : -1;
    *status = 0;
    if (enabled) {
        AVStream *st = avformat_new_stream(j->format, NULL);
        if (!st) *status = AVERROR(ENOMEM);
        else {
            st->codecpar->codec_id = AV_CODEC_ID_EIA_608; st->codecpar->codec_type = AVMEDIA_TYPE_SUBTITLE;
            st->time_base = j->format->streams[index]->time_base;
        }
    }
    return true;
}

bool ff_vive_lavfi_log_graph(uint64_t ref, uint64_t issue, uint64_t link)
{
    AVFormatContext *s = opening(ref)->format;
    if (issue == 0) av_log(s, AV_LOG_ERROR, "Only one of the graph or graph_file options must be specified\n");
    else if (issue == 1) av_log(s, AV_LOG_ERROR, "Open inputs in the filtergraph are not acceptable\n");
    else if (issue == 2) av_log(s, AV_LOG_ERROR, "Missing required buffersink filter, aborting.\n");
    else av_log(s, AV_LOG_ERROR, "Output '%s' is not a video or audio output, not yet supported\n", pad(link)->name);
    return true;
}

bool ff_vive_lavfi_close_links(uint64_t ref)
{
    LavfiOpen *j = opening(ref);
    avfilter_inout_free(&j->inputs); avfilter_inout_free(&j->outputs);
    return true;
}

bool ff_vive_lavfi_close(uint64_t ref)
{
    AVFormatContext *f = (void *)(uintptr_t)ref; LavfiContext *s = f->priv_data;
    av_freep(&s->sink_stream_map); av_freep(&s->sink_eof); av_freep(&s->stream_sink_map);
    av_freep(&s->sink_stream_subcc_map); av_freep(&s->sinks); avfilter_graph_free(&s->graph);
    av_packet_unref(&s->subcc_packet);
    return true;
}

static int lavfi_read_header(AVFormatContext *f)
{
    LavfiOpen j = { .format = f, .state = f->priv_data, .video_sink=avfilter_get_by_name("buffersink"),
                    .audio_sink=avfilter_get_by_name("abuffersink") };
    uint64_t code;
    return vive_lavfi_open((uintptr_t)&j, AVERROR(EINVAL), AVERROR(ENOMEM), AVERROR_FILTER_NOT_FOUND, &code)
           ? (int)(int64_t)code : AVERROR_BUG;
}

static int lavfi_read_close(AVFormatContext *f)
{
    uint64_t code;
    return vive_lavfi_close((uintptr_t)f, &code) ? (int)(int64_t)code : AVERROR_BUG;
}
