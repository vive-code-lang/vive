/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "lifetime_abi.h"

static AVFormatContext *life_context(uint64_t p) { return (AVFormatContext *)(uintptr_t)p; }
static AVStreamGroup *life_group(uint64_t p) { return (AVStreamGroup *)(uintptr_t)p; }
static AVStream *life_stream(uint64_t p) { return (AVStream *)(uintptr_t)p; }

bool ff_vive_life_load(uint64_t slot, uint64_t *value)
{
    void *ptr;
    memcpy(&ptr, (const void *)(uintptr_t)slot, sizeof(ptr));
    *value = (uintptr_t)ptr;
    return true;
}

bool ff_vive_life_freep(uint64_t slot)
{
    av_freep((void *)(uintptr_t)slot);
    return true;
}

bool ff_vive_life_free(uint64_t object)
{
    av_free((void *)(uintptr_t)object);
    return true;
}

bool ff_vive_life_unref(uint64_t packet)
{
    av_packet_unref((AVPacket *)(uintptr_t)packet);
    return true;
}

bool ff_vive_life_packet_free(uint64_t slot)
{
    av_packet_free((AVPacket **)(uintptr_t)slot);
    return true;
}

bool ff_vive_life_parser_close(uint64_t parser)
{
    av_parser_close((AVCodecParserContext *)(uintptr_t)parser);
    return true;
}

bool ff_vive_life_codec_free(uint64_t slot)
{
    avcodec_free_context((AVCodecContext **)(uintptr_t)slot);
    return true;
}

bool ff_vive_life_filter_free(uint64_t slot)
{
    av_bsf_free((AVBSFContext **)(uintptr_t)slot);
    return true;
}

bool ff_vive_life_dict_free(uint64_t slot)
{
    av_dict_free((AVDictionary **)(uintptr_t)slot);
    return true;
}

bool ff_vive_life_params_free(uint64_t slot)
{
    avcodec_parameters_free((AVCodecParameters **)(uintptr_t)slot);
    return true;
}

bool ff_vive_life_list_free(uint64_t list)
{
    avpriv_packet_list_free((PacketList *)(uintptr_t)list);
    return true;
}

bool ff_vive_life_options_free(uint64_t object)
{
    av_opt_free((void *)(uintptr_t)object);
    return true;
}

bool ff_vive_life_picture(uint64_t stream, uint64_t *packet, uint64_t *data)
{
    AVPacket *p = &life_stream(stream)->attached_pic;
    *packet = (uintptr_t)p;
    *data = (uintptr_t)p->data;
    return true;
}

bool ff_vive_life_codec_storage(uint64_t stream, uint64_t *parser, uint64_t *codec, uint64_t *filter, uint64_t *index, uint64_t *probe, uint64_t *packet, uint64_t *extra, uint64_t *info)
{
    FFStream *s = ffstream(life_stream(stream));
    *parser = (uintptr_t)s->parser;
    *codec = (uintptr_t)&s->avctx;
    *filter = (uintptr_t)&s->bsfc;
    *index = (uintptr_t)&s->index_entries;
    *probe = (uintptr_t)&s->probe_data.buf;
    *packet = (uintptr_t)&s->parse_pkt;
    *extra = (uintptr_t)&s->extract_extradata.bsf;
    *info = (uintptr_t)&s->info;
    return true;
}

bool ff_vive_life_stream_storage(uint64_t stream, uint64_t *metadata, uint64_t *params, uint64_t *priv)
{
    AVStream *s = life_stream(stream);
    *metadata = (uintptr_t)&s->metadata;
    *params = (uintptr_t)&s->codecpar;
    *priv = (uintptr_t)&s->priv_data;
    return true;
}

bool ff_vive_life_error_storage(uint64_t stream, uint64_t *slot)
{
    *slot = (uintptr_t)&ffstream(life_stream(stream))->info->duration_error;
    return true;
}

bool ff_vive_life_group_storage(uint64_t group, uint64_t *streams, uint64_t *metadata, uint64_t *priv)
{
    AVStreamGroup *g = life_group(group);
    *streams = (uintptr_t)&g->streams;
    *metadata = (uintptr_t)&g->metadata;
    *priv = (uintptr_t)&g->priv_data;
    return true;
}

bool ff_vive_life_group_params(uint64_t group, uint64_t *kind, uint64_t *slot)
{
    AVStreamGroup *g = life_group(group);
    *kind = g->type;
    *slot = (uintptr_t)&g->params;
    return true;
}

bool ff_vive_life_element_free(uint64_t slot)
{
    av_iamf_audio_element_free((AVIAMFAudioElement **)(uintptr_t)slot);
    return true;
}

bool ff_vive_life_mix_free(uint64_t slot)
{
    av_iamf_mix_presentation_free((AVIAMFMixPresentation **)(uintptr_t)slot);
    return true;
}

bool ff_vive_life_offset_storage(uint64_t grid, uint64_t *slot)
{
    *slot = (uintptr_t)&((AVStreamGroupTileGrid *)(uintptr_t)grid)->offsets;
    return true;
}

bool ff_vive_life_tile_side_data(uint64_t grid)
{
    AVStreamGroupTileGrid *g = (AVStreamGroupTileGrid *)(uintptr_t)grid;
    av_packet_side_data_free(&g->coded_side_data, &g->nb_coded_side_data);
    return true;
}

bool ff_vive_life_stream_count(uint64_t ctx, uint64_t *count)
{
    *count = life_context(ctx)->nb_streams;
    return true;
}

bool ff_vive_life_set_stream_count(uint64_t ctx, uint64_t count)
{
    life_context(ctx)->nb_streams = count;
    return true;
}

bool ff_vive_life_stream_slot(uint64_t ctx, uint64_t index, uint64_t *slot)
{
    *slot = (uintptr_t)&life_context(ctx)->streams[index];
    return true;
}

bool ff_vive_life_group_count(uint64_t ctx, uint64_t *count)
{
    *count = life_context(ctx)->nb_stream_groups;
    return true;
}

bool ff_vive_life_set_group_count(uint64_t ctx, uint64_t count)
{
    life_context(ctx)->nb_stream_groups = count;
    return true;
}

bool ff_vive_life_group_slot(uint64_t ctx, uint64_t index, uint64_t *slot)
{
    *slot = (uintptr_t)&life_context(ctx)->stream_groups[index];
    return true;
}

bool ff_vive_life_program_count(uint64_t ctx, uint64_t *count)
{
    *count = life_context(ctx)->nb_programs;
    return true;
}

bool ff_vive_life_set_program_count(uint64_t ctx, uint64_t count)
{
    life_context(ctx)->nb_programs = count;
    return true;
}

bool ff_vive_life_program_slot(uint64_t ctx, uint64_t index, uint64_t *slot)
{
    *slot = (uintptr_t)&life_context(ctx)->programs[index];
    return true;
}

bool ff_vive_life_chapter_count(uint64_t ctx, uint64_t *count)
{
    *count = life_context(ctx)->nb_chapters;
    return true;
}

bool ff_vive_life_set_chapter_count(uint64_t ctx, uint64_t count)
{
    life_context(ctx)->nb_chapters = count;
    return true;
}

bool ff_vive_life_chapter_slot(uint64_t ctx, uint64_t index, uint64_t *slot)
{
    *slot = (uintptr_t)&life_context(ctx)->chapters[index];
    return true;
}

bool ff_vive_life_lists(uint64_t ctx, uint64_t *parsed, uint64_t *buffered, uint64_t *raw)
{
    FormatContextInternal *f = ff_fc_internal(life_context(ctx));
    *parsed = (uintptr_t)&f->parse_queue;
    *buffered = (uintptr_t)&f->fc.packet_buffer;
    *raw = (uintptr_t)&f->raw_packet_buffer;
    return true;
}

bool ff_vive_life_raw_size(uint64_t ctx, uint64_t size)
{
    ff_fc_internal(life_context(ctx))->raw_packet_buffer_size = size;
    return true;
}

bool ff_vive_life_mux_state(uint64_t ctx, uint64_t *deinit, uint64_t *initialized)
{
    AVFormatContext *s = life_context(ctx);
    *deinit = s->oformat && ffofmt(s->oformat)->deinit;
    *initialized = ff_fc_internal(s)->initialized;
    return true;
}

bool ff_vive_life_deinit(uint64_t ctx)
{
    AVFormatContext *s = life_context(ctx);
    ffofmt(s->oformat)->deinit(s);
    return true;
}

bool ff_vive_life_private_options(uint64_t ctx, uint64_t output, uint64_t *klass, uint64_t *data)
{
    AVFormatContext *s = life_context(ctx);
    const AVClass *cls = output ? (s->oformat ? s->oformat->priv_class : NULL)
                                : (s->iformat ? s->iformat->priv_class : NULL);
    *klass = (uintptr_t)cls;
    *data = (uintptr_t)s->priv_data;
    return true;
}

bool ff_vive_life_program_storage(uint64_t program, uint64_t *metadata, uint64_t *indices)
{
    AVProgram *p = (AVProgram *)(uintptr_t)program;
    *metadata = (uintptr_t)&p->metadata;
    *indices = (uintptr_t)&p->stream_index;
    return true;
}

bool ff_vive_life_chapter_metadata(uint64_t chapter, uint64_t *metadata)
{
    *metadata = (uintptr_t)&((AVChapter *)(uintptr_t)chapter)->metadata;
    return true;
}

bool ff_vive_life_context_storage(uint64_t ctx, uint64_t *streams, uint64_t *groups, uint64_t *programs, uint64_t *priv, uint64_t *chapters, uint64_t *url, uint64_t *name)
{
    AVFormatContext *s = life_context(ctx);
    *streams = (uintptr_t)&s->streams;
    *groups = (uintptr_t)&s->stream_groups;
    *programs = (uintptr_t)&s->programs;
    *priv = (uintptr_t)&s->priv_data;
    *chapters = (uintptr_t)&s->chapters;
    *url = (uintptr_t)&s->url;
    *name = (uintptr_t)&s->name;
    return true;
}

bool ff_vive_life_internal_storage(uint64_t ctx, uint64_t *metadata, uint64_t *id3, uint64_t *packet, uint64_t *parse)
{
    AVFormatContext *s = life_context(ctx);
    FFFormatContext *f = ffformatcontext(s);
    *metadata = (uintptr_t)&s->metadata;
    *id3 = (uintptr_t)&f->id3v2_meta;
    *packet = (uintptr_t)&f->pkt;
    *parse = (uintptr_t)&f->parse_pkt;
    return true;
}

bool ff_vive_life_has_input(uint64_t ctx, uint64_t *yes)
{
    *yes = !!life_context(ctx)->iformat;
    return true;
}

bool ff_vive_life_new_stream(uint64_t ctx, uint64_t *stream)
{
    *stream = (uintptr_t)avformat_new_stream(life_context(ctx), NULL);
    return true;
}

bool ff_vive_life_copy_header(uint64_t dst, uint64_t src)
{
    AVStream *d = life_stream(dst);
    const AVStream *s = life_stream(src);
    d->id                  = s->id;
    d->time_base           = s->time_base;
    d->start_time          = s->start_time;
    d->duration            = s->duration;
    d->nb_frames           = s->nb_frames;
    d->disposition         = s->disposition;
    d->discard             = s->discard;
    d->sample_aspect_ratio = s->sample_aspect_ratio;
    d->avg_frame_rate      = s->avg_frame_rate;
    d->event_flags         = s->event_flags;
    d->r_frame_rate        = s->r_frame_rate;
    d->pts_wrap_bits       = s->pts_wrap_bits;
    return true;
}

bool ff_vive_life_copy_dict(uint64_t dst, uint64_t source, uint64_t *status)
{
    *status = av_dict_copy((AVDictionary **)(uintptr_t)dst, (const AVDictionary *)(uintptr_t)source, 0);
    return true;
}

bool ff_vive_life_copy_params(uint64_t dst, uint64_t source, uint64_t *status)
{
    *status = avcodec_parameters_copy((AVCodecParameters *)(uintptr_t)dst, (const AVCodecParameters *)(uintptr_t)source);
    return true;
}

bool ff_vive_life_ref_packet(uint64_t dst, uint64_t src, uint64_t *status)
{
    *status = av_packet_ref((AVPacket *)(uintptr_t)dst, (const AVPacket *)(uintptr_t)src);
    return true;
}

void ff_free_stream(AVStream **pst)
{
    av_assert0(vive_format_lifetime_free_stream((uintptr_t)pst));
}

void ff_free_stream_group(AVStreamGroup **pstg)
{
    av_assert0(vive_format_lifetime_free_group((uintptr_t)pstg));
}

void ff_remove_stream(AVFormatContext *s, AVStream *st)
{
    av_assert0(vive_format_lifetime_remove_stream((uintptr_t)s, (uintptr_t)st));
}

void ff_remove_stream_group(AVFormatContext *s, AVStreamGroup *stg)
{
    av_assert0(vive_format_lifetime_remove_group((uintptr_t)s, (uintptr_t)stg));
}

void ff_flush_packet_queue(AVFormatContext *s)
{
    av_assert0(vive_format_lifetime_flush((uintptr_t)s));
}

void avformat_free_context(AVFormatContext *s)
{
    av_assert0(vive_format_lifetime_free_context((uintptr_t)s));
}

AVStream *ff_stream_clone(AVFormatContext *s, const AVStream *src)
{
    uint64_t stream;
    av_assert0(vive_format_lifetime_clone((uintptr_t)s, (uintptr_t)src, &stream));
    return life_stream(stream);
}
