/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FORMAT_CONTEXT_BRIDGE_H
#define VIVE_FORMAT_CONTEXT_BRIDGE_H
#include <vive_format_context.h>

#define FMT_ADDR(p) ((uint64_t)(uintptr_t)(p))
#define FMT_PTR(type, value) ((type *)(uintptr_t)(value))

static const AVClass av_format_context_class, stream_class, stream_group_class;
static const AVClass tile_grid_class, lcevc_class;
static const AVOption *format_disposition_options(void);
static int io_open_default(AVFormatContext *, AVIOContext **, const char *, int, AVDictionary **);
static int io_close2_default(AVFormatContext *, AVIOContext *);

bool ff_vive_format_class_entry(uint64_t state, uint64_t cursor, uint64_t *present,
                                uint64_t *next, uint64_t *class_address)
{
    void *it = FMT_PTR(void, cursor);
    if (state == 1) {
        const AVOutputFormat *fmt = av_muxer_iterate(&it);
        *present = !!fmt;
        *class_address = fmt ? FMT_ADDR(fmt->priv_class) : 0;
    } else {
        const AVInputFormat *fmt = av_demuxer_iterate(&it);
        *present = !!fmt;
        *class_address = fmt ? FMT_ADDR(fmt->priv_class) : 0;
    }
    av_assert0(!((uintptr_t)it >> 16));
    *next = FMT_ADDR(it);
    return true;
}

bool ff_vive_format_group_class(uint64_t kind, uint64_t *result)
{
    switch (kind) {
    case AV_STREAM_GROUP_PARAMS_IAMF_AUDIO_ELEMENT: *result = FMT_ADDR(av_iamf_audio_element_get_class()); break;
    case AV_STREAM_GROUP_PARAMS_IAMF_MIX_PRESENTATION: *result = FMT_ADDR(av_iamf_mix_presentation_get_class()); break;
    case AV_STREAM_GROUP_PARAMS_TILE_GRID: *result = FMT_ADDR(&tile_grid_class); break;
    default: *result = FMT_ADDR(&lcevc_class); break;
    }
    return true;
}

bool ff_vive_format_context_alloc(uint64_t *out)
{
    FormatContextInternal *fci = av_mallocz(sizeof(*fci));
    AVFormatContext *s = fci ? &fci->fc.pub : NULL;
    if (s) {
        s->av_class = &av_format_context_class;
        s->io_open = io_open_default;
        s->io_close2 = io_close2_default;
        av_opt_set_defaults(s);
    }
    *out = FMT_ADDR(s);
    return true;
}

bool ff_vive_format_context_packet(uint64_t address, uint64_t which, uint64_t *present)
{
    FFFormatContext *context = ffformatcontext(FMT_PTR(AVFormatContext, address));
    AVPacket **slot = which ? &context->parse_pkt : &context->pkt;
    *present = !!(*slot = av_packet_alloc());
    return true;
}

bool ff_vive_format_context_free(uint64_t address)
{
    avformat_free_context(FMT_PTR(AVFormatContext, address));
    return true;
}

bool ff_vive_format_stream_limit(uint64_t address)
{
    AVFormatContext *s = FMT_PTR(AVFormatContext, address);
    av_log(s, AV_LOG_ERROR, "Number of streams exceeds max_streams parameter (%d), see the documentation if you wish to increase it\n", s->max_streams);
    return true;
}

bool ff_vive_format_stream_slot(uint64_t address, uint64_t *room)
{
    AVFormatContext *s = FMT_PTR(AVFormatContext, address);
    AVStream **streams = av_realloc_array(s->streams, s->nb_streams + 1, sizeof(*streams));
    if (streams) s->streams = streams;
    *room = !!streams;
    return true;
}

bool ff_vive_format_stream_alloc(uint64_t *out)
{
    FFStream *stream = av_mallocz(sizeof(*stream));
    if (stream) stream->pub.av_class = &stream_class;
    *out = FMT_ADDR(stream);
    return true;
}

bool ff_vive_format_stream_parameters(uint64_t address, uint64_t *present)
{
    FFStream *stream = FMT_PTR(FFStream, address);
    *present = !!(stream->pub.codecpar = avcodec_parameters_alloc());
    return true;
}

bool ff_vive_format_stream_packet(uint64_t ctx, uint64_t address, uint64_t *present)
{
    FFStream *stream = FMT_PTR(FFStream, address);
    stream->fmtctx = FMT_PTR(AVFormatContext, ctx);
    *present = !!(stream->parse_pkt = av_packet_alloc());
    return true;
}

bool ff_vive_format_stream_decoder(uint64_t address, uint64_t *present)
{
    FFStream *stream = FMT_PTR(FFStream, address);
    *present = !!(stream->avctx = avcodec_alloc_context3(NULL));
    return true;
}

bool ff_vive_format_stream_info(uint64_t address, uint64_t *present)
{
    FFStream *stream = FMT_PTR(FFStream, address);
    *present = !!(stream->info = av_mallocz(sizeof(*stream->info)));
    if (stream->info) {
#if FF_API_R_FRAME_RATE
        stream->info->last_dts = AV_NOPTS_VALUE;
#endif
        stream->info->fps_first_dts = stream->info->fps_last_dts = AV_NOPTS_VALUE;
        avpriv_set_pts_info(&stream->pub, 33, 1, 90000);
    }
    return true;
}

bool ff_vive_format_stream_timing(uint64_t address, uint64_t current)
{
    FFStream *stream = FMT_PTR(FFStream, address);
    stream->cur_dts = current;
    stream->pub.start_time = stream->pub.duration = stream->first_dts = AV_NOPTS_VALUE;
    stream->pts_wrap_reference = stream->last_IP_pts = stream->last_dts_for_order_check = AV_NOPTS_VALUE;
    stream->probe_packets = stream->fmtctx->max_probe_packets;
    stream->pts_wrap_behavior = AV_PTS_WRAP_IGNORE;
    stream->pub.sample_aspect_ratio = (AVRational) { 0, 1 };
#if FF_API_INTERNAL_TIMING
    stream->transferred_mux_tb = (AVRational) { 0, 1 };
#endif
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(stream->pts_buffer); ++i) stream->pts_buffer[i] = AV_NOPTS_VALUE;
    stream->need_context_update = 1;
    return true;
}

bool ff_vive_format_stream_commit(uint64_t ctx, uint64_t address)
{
    AVFormatContext *s = FMT_PTR(AVFormatContext, ctx);
    AVStream *st = &FMT_PTR(FFStream, address)->pub;
    st->index = s->nb_streams;
    s->streams[s->nb_streams++] = st;
    return true;
}

bool ff_vive_format_stream_free(uint64_t address)
{
    AVStream *stream = &FMT_PTR(FFStream, address)->pub;
    ff_free_stream(&stream);
    return true;
}

bool ff_vive_format_group_slot(uint64_t ctx, uint64_t *present)
{
    AVFormatContext *s = FMT_PTR(AVFormatContext, ctx);
    AVStreamGroup **groups = av_realloc_array(s->stream_groups, s->nb_stream_groups + 1, sizeof(*groups));
    if (groups) s->stream_groups = groups;
    *present = !!groups;
    return true;
}

bool ff_vive_format_group_alloc(uint64_t type, uint64_t *out)
{
    FFStreamGroup *group = av_mallocz(sizeof(*group));
    if (group) {
        group->pub.av_class = &stream_group_class;
        av_opt_set_defaults(&group->pub);
        group->pub.type = type;
    }
    *out = FMT_ADDR(group);
    return true;
}

bool ff_vive_format_group_parameter(uint64_t address, uint64_t kind, uint64_t *present)
{
    AVStreamGroup *g = &FMT_PTR(FFStreamGroup, address)->pub;
    switch (kind) {
    case AV_STREAM_GROUP_PARAMS_IAMF_AUDIO_ELEMENT: *present = !!(g->params.iamf_audio_element = av_iamf_audio_element_alloc()); break;
    case AV_STREAM_GROUP_PARAMS_IAMF_MIX_PRESENTATION: *present = !!(g->params.iamf_mix_presentation = av_iamf_mix_presentation_alloc()); break;
    case AV_STREAM_GROUP_PARAMS_TILE_GRID:
        *present = !!(g->params.tile_grid = av_mallocz(sizeof(*g->params.tile_grid)));
        if (*present) { g->params.tile_grid->av_class = &tile_grid_class; av_opt_set_defaults(g->params.tile_grid); }
        break;
    default:
        *present = !!(g->params.lcevc = av_mallocz(sizeof(*g->params.lcevc)));
        if (*present) { g->params.lcevc->av_class = &lcevc_class; av_opt_set_defaults(g->params.lcevc); }
        break;
    }
    return true;
}

bool ff_vive_format_group_type(uint64_t address, uint64_t kind)
{
    FMT_PTR(FFStreamGroup, address)->pub.type = kind;
    return true;
}

bool ff_vive_format_group_options(uint64_t address, uint64_t opts, uint64_t *status)
{
    *status = av_opt_set_dict2(&FMT_PTR(FFStreamGroup, address)->pub, FMT_PTR(AVDictionary *, opts), AV_OPT_SEARCH_CHILDREN);
    return true;
}

bool ff_vive_format_group_commit(uint64_t ctx, uint64_t address)
{
    AVFormatContext *s = FMT_PTR(AVFormatContext, ctx);
    FFStreamGroup *g = FMT_PTR(FFStreamGroup, address);
    g->fmtctx = s;
    g->pub.index = s->nb_stream_groups;
    s->stream_groups[s->nb_stream_groups++] = &g->pub;
    return true;
}

bool ff_vive_format_group_free(uint64_t address)
{
    AVStreamGroup *group = &FMT_PTR(FFStreamGroup, address)->pub;
    ff_free_stream_group(&group);
    return true;
}

bool ff_vive_format_group_stream_index(uint64_t address, uint64_t index, uint64_t *out)
{
    *out = FMT_PTR(AVStreamGroup, address)->streams[index]->index;
    return true;
}

bool ff_vive_format_group_append_stream(uint64_t address, uint64_t stream, uint64_t *status)
{
    AVStreamGroup *g = FMT_PTR(AVStreamGroup, address);
    AVStream **items = av_realloc_array(g->streams, g->nb_streams + 1, sizeof(*items));
    if (items) {
        g->streams = items;
        g->streams[g->nb_streams++] = FMT_PTR(AVStream, stream);
    }
    *status = items ? 0 : AVERROR(ENOMEM);
    return true;
}

bool ff_vive_format_option_row(uint64_t index, uint64_t *name, uint64_t *type, uint64_t *unit, uint64_t *value)
{
    const AVOption *option = &format_disposition_options()[index];
    *name = FMT_ADDR(option->name);
    *type = option->type;
    *unit = FMT_ADDR(option->unit);
    *value = option->default_val.i64;
    return true;
}

bool ff_vive_format_strings_equal(uint64_t a, uint64_t b, uint64_t *equal)
{
    *equal = !strcmp(FMT_PTR(const char, a), FMT_PTR(const char, b));
    return true;
}
#endif
