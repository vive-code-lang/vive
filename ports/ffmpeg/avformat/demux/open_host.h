/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "open_abi.h"

static int codec_close(FFStream *sti);

typedef struct DOpenJob {
    AVFormatContext **output;
    const char *filename;
    const AVInputFormat *format;
    AVDictionary **options;
    AVDictionary *tmp;
    ID3v2ExtraMeta *extra;
} DOpenJob;

static DOpenJob *dopen_job(uint64_t p)             { return (DOpenJob *)(uintptr_t)p; }
static AVFormatContext *dopen_ctx(uint64_t p)      { return (AVFormatContext *)(uintptr_t)p; }
static AVStream *dopen_stream(uint64_t p)          { return (AVStream *)(uintptr_t)p; }
static const AVInputFormat *dopen_fmt(uint64_t p)  { return (const AVInputFormat *)(uintptr_t)p; }

bool ff_vive_dopen_errors(uint64_t *invalid, uint64_t *nomem)
{
    *invalid = AVERROR(EINVAL);
    *nomem = AVERROR(ENOMEM);
    return true;
}

bool ff_vive_dopen_handles(uint64_t job, uint64_t *ctx, uint64_t *forced, uint64_t *options)
{
    DOpenJob *j = dopen_job(job);
    *ctx = (uintptr_t)*j->output;
    *forced = (uintptr_t)j->format;
    *options = (uintptr_t)j->options;
    return true;
}

bool ff_vive_dopen_allocate(uint64_t *ctx)
{
    *ctx = (uintptr_t)avformat_alloc_context();
    return true;
}

bool ff_vive_dopen_valid_context(uint64_t ctx, uint64_t *ok)
{
    *ok = (uintptr_t)dopen_ctx(ctx)->av_class;
    return true;
}

bool ff_vive_dopen_publish(uint64_t job, uint64_t ctx)
{
    *dopen_job(job)->output = dopen_ctx(ctx);
    return true;
}

bool ff_vive_dopen_set_format(uint64_t ctx, uint64_t fmt)
{
    dopen_ctx(ctx)->iformat = dopen_fmt(fmt);
    return true;
}

bool ff_vive_dopen_copy_options(uint64_t job)
{
    DOpenJob *j = dopen_job(job);
    av_dict_copy(&j->tmp, *j->options, 0);
    return true;
}

bool ff_vive_dopen_apply_options(uint64_t job, uint64_t object, uint64_t *status)
{
    *status = av_opt_set_dict((void *)(uintptr_t)object, &dopen_job(job)->tmp);
    return true;
}

bool ff_vive_dopen_return_options(uint64_t job)
{
    DOpenJob *j = dopen_job(job);
    av_dict_free(j->options);
    *j->options = j->tmp;
    return true;
}

bool ff_vive_dopen_free_options(uint64_t job)
{
    av_dict_free(&dopen_job(job)->tmp);
    return true;
}

bool ff_vive_dopen_set_url(uint64_t job, uint64_t ctx, uint64_t *url)
{
    const char *name = dopen_job(job)->filename;
    *url = (uintptr_t)(dopen_ctx(ctx)->url = av_strdup(name ? name : ""));
    return true;
}

bool ff_vive_dopen_input_fields(uint64_t ctx, uint64_t *io, uint64_t *fmt, uint64_t *flags)
{
    const AVFormatContext *s = dopen_ctx(ctx);
    *io = (uintptr_t)s->pb;
    *fmt = (uintptr_t)s->iformat;
    *flags = s->flags;
    return true;
}

bool ff_vive_dopen_mark_custom(uint64_t ctx)
{
    dopen_ctx(ctx)->flags |= AVFMT_FLAG_CUSTOM_IO;
    return true;
}

bool ff_vive_dopen_public_flags(uint64_t fmt, uint64_t *flags)
{
    *flags = dopen_fmt(fmt)->flags;
    return true;
}

bool ff_vive_dopen_private_flags(uint64_t fmt, uint64_t *flags)
{
    *flags = ffifmt(dopen_fmt(fmt))->flags_internal;
    return true;
}

bool ff_vive_dopen_probe_url(uint64_t job, uint64_t ctx, uint64_t score, uint64_t *fmt, uint64_t *result)
{
    AVProbeData pd = { .filename = dopen_job(job)->filename };
    int value = score;
    const AVInputFormat *format = av_probe_input_format2(&pd, 0, &value);
    dopen_ctx(ctx)->iformat = format;
    *fmt = (uintptr_t)format;
    *result = value;
    return true;
}

bool ff_vive_dopen_io_open(uint64_t job, uint64_t ctx, uint64_t *status)
{
    AVFormatContext *s = dopen_ctx(ctx);
    DOpenJob *j = dopen_job(job);
    *status = s->io_open(s, &s->pb, j->filename, AVIO_FLAG_READ | s->avio_flags, &j->tmp);
    return true;
}

bool ff_vive_dopen_probe_io(uint64_t job, uint64_t ctx, uint64_t *status)
{
    AVFormatContext *s = dopen_ctx(ctx);
    *status = av_probe_input_buffer2(s->pb, &s->iformat, dopen_job(job)->filename,
                                     s, 0, s->format_probesize);
    return true;
}

bool ff_vive_dopen_probe_score(uint64_t ctx, uint64_t score)
{
    dopen_ctx(ctx)->probe_score = score;
    return true;
}

bool ff_vive_dopen_protocol_lists(uint64_t ctx, uint64_t io, uint64_t black, uint64_t *own, uint64_t *source)
{
    AVFormatContext *s = dopen_ctx(ctx);
    AVIOContext *pb = (AVIOContext *)(uintptr_t)io;
    *own = (uintptr_t)(black ? s->protocol_blacklist : s->protocol_whitelist);
    *source = (uintptr_t)(black ? pb->protocol_blacklist : pb->protocol_whitelist);
    return true;
}

bool ff_vive_dopen_copy_list(uint64_t ctx, uint64_t black, uint64_t source, uint64_t *copy)
{
    AVFormatContext *s = dopen_ctx(ctx);
    char **field = black ? &s->protocol_blacklist : &s->protocol_whitelist;
    *copy = (uintptr_t)(*field = av_strdup((const char *)(uintptr_t)source));
    return true;
}

bool ff_vive_dopen_whitelist(uint64_t ctx, uint64_t *list)
{
    *list = (uintptr_t)dopen_ctx(ctx)->format_whitelist;
    return true;
}

bool ff_vive_dopen_listed(uint64_t fmt, uint64_t list, uint64_t *match)
{
    *match = av_match_list(dopen_fmt(fmt)->name, (const char *)(uintptr_t)list, ',');
    return true;
}

bool ff_vive_dopen_skip_initial(uint64_t ctx)
{
    AVFormatContext *s = dopen_ctx(ctx);
    avio_skip(s->pb, s->skip_initial_bytes);
    return true;
}

bool ff_vive_dopen_numbered(uint64_t job, uint64_t *ok)
{
    *ok = av_filename_number_test(dopen_job(job)->filename);
    return true;
}

bool ff_vive_dopen_unset_times(uint64_t ctx)
{
    dopen_ctx(ctx)->duration = dopen_ctx(ctx)->start_time = AV_NOPTS_VALUE;
    return true;
}

bool ff_vive_dopen_private_layout(uint64_t fmt, uint64_t *size, uint64_t *klass)
{
    const AVInputFormat *f = dopen_fmt(fmt);
    *size = ffifmt(f)->priv_data_size;
    *klass = (uintptr_t)f->priv_class;
    return true;
}

bool ff_vive_dopen_alloc_private(uint64_t ctx, uint64_t size, uint64_t *data)
{
    *data = (uintptr_t)(dopen_ctx(ctx)->priv_data = av_mallocz(size));
    return true;
}

bool ff_vive_dopen_defaults(uint64_t data, uint64_t klass)
{
    void *p = (void *)(uintptr_t)data;
    *(const AVClass **)p = (const AVClass *)(uintptr_t)klass;
    av_opt_set_defaults(p);
    return true;
}

bool ff_vive_dopen_id3_read(uint64_t job, uint64_t ctx)
{
    AVFormatContext *s = dopen_ctx(ctx);
    ff_id3v2_read_dict(s->pb, &ffformatcontext(s)->id3v2_meta, ID3v2_DEFAULT_MAGIC,
                       &dopen_job(job)->extra);
    return true;
}

bool ff_vive_dopen_header_method(uint64_t fmt, uint64_t *method)
{
    *method = !!ffifmt(dopen_fmt(fmt))->read_header;
    return true;
}

bool ff_vive_dopen_read_header(uint64_t ctx, uint64_t fmt, uint64_t *status)
{
    *status = ffifmt(dopen_fmt(fmt))->read_header(dopen_ctx(ctx));
    return true;
}

bool ff_vive_dopen_close_method(uint64_t fmt, uint64_t *method)
{
    *method = !!ffifmt(dopen_fmt(fmt))->read_close;
    return true;
}

bool ff_vive_dopen_read_close(uint64_t ctx, uint64_t fmt)
{
    ffifmt(dopen_fmt(fmt))->read_close(dopen_ctx(ctx));
    return true;
}

bool ff_vive_dopen_metadata(uint64_t ctx, uint64_t *main, uint64_t *id3)
{
    AVFormatContext *s = dopen_ctx(ctx);
    *main = (uintptr_t)s->metadata;
    *id3 = (uintptr_t)ffformatcontext(s)->id3v2_meta;
    return true;
}

bool ff_vive_dopen_adopt_metadata(uint64_t ctx)
{
    AVFormatContext *s = dopen_ctx(ctx);
    s->metadata = ffformatcontext(s)->id3v2_meta;
    ffformatcontext(s)->id3v2_meta = NULL;
    return true;
}

bool ff_vive_dopen_free_metadata(uint64_t ctx)
{
    av_dict_free(&ffformatcontext(dopen_ctx(ctx))->id3v2_meta);
    return true;
}

bool ff_vive_dopen_extra(uint64_t job, uint64_t *tags)
{
    *tags = (uintptr_t)dopen_job(job)->extra;
    return true;
}

bool ff_vive_dopen_id3_picture(uint64_t ctx, uint64_t tags, uint64_t *status)
{
    *status = ff_id3v2_parse_apic(dopen_ctx(ctx), (ID3v2ExtraMeta *)(uintptr_t)tags);
    return true;
}

bool ff_vive_dopen_id3_chapters(uint64_t ctx, uint64_t tags, uint64_t *status)
{
    *status = ff_id3v2_parse_chapters(dopen_ctx(ctx), (ID3v2ExtraMeta *)(uintptr_t)tags);
    return true;
}

bool ff_vive_dopen_id3_private(uint64_t ctx, uint64_t tags, uint64_t *status)
{
    *status = ff_id3v2_parse_priv(dopen_ctx(ctx), (ID3v2ExtraMeta *)(uintptr_t)tags);
    return true;
}

bool ff_vive_dopen_id3_free(uint64_t job)
{
    ff_id3v2_free_extra_meta(&dopen_job(job)->extra);
    return true;
}

bool ff_vive_dopen_queue_pictures(uint64_t ctx, uint64_t *status)
{
    *status = avformat_queue_attached_pictures(dopen_ctx(ctx));
    return true;
}

bool ff_vive_dopen_data_offset(uint64_t ctx, uint64_t *offset)
{
    *offset = ffformatcontext(dopen_ctx(ctx))->data_offset;
    return true;
}

bool ff_vive_dopen_record_position(uint64_t ctx)
{
    AVFormatContext *s = dopen_ctx(ctx);
    ffformatcontext(s)->data_offset = avio_tell(s->pb);
    return true;
}

bool ff_vive_dopen_reset_raw_size(uint64_t ctx)
{
    ff_fc_internal(dopen_ctx(ctx))->raw_packet_buffer_size = 0;
    return true;
}

bool ff_vive_dopen_release_io(uint64_t ctx)
{
    avio_closep(&dopen_ctx(ctx)->pb);
    return true;
}

bool ff_vive_dopen_format_io_close(uint64_t ctx, uint64_t io)
{
    AVIOContext *pb = (AVIOContext *)(uintptr_t)io;
    ff_format_io_close(dopen_ctx(ctx), &pb);
    return true;
}

bool ff_vive_dopen_release_context(uint64_t ctx)
{
    avformat_free_context(dopen_ctx(ctx));
    return true;
}

bool ff_vive_dopen_named(uint64_t fmt, const uint8_t *label, size_t length, uint64_t *match)
{
    const char *name = dopen_fmt(fmt)->name;
    *match = strlen(name) == length && !memcmp(name, label, length);
    return true;
}

bool ff_vive_dopen_stream_count(uint64_t ctx, uint64_t *count)
{
    *count = dopen_ctx(ctx)->nb_streams;
    return true;
}

bool ff_vive_dopen_stream_at(uint64_t ctx, uint64_t index, uint64_t *stream)
{
    *stream = (uintptr_t)dopen_ctx(ctx)->streams[index];
    return true;
}

bool ff_vive_dopen_needs_update(uint64_t stream, uint64_t *dirty)
{
    *dirty = ffstream(dopen_stream(stream))->need_context_update;
    return true;
}

bool ff_vive_dopen_is_open(uint64_t stream, uint64_t *yes)
{
    *yes = avcodec_is_open(ffstream(dopen_stream(stream))->avctx);
    return true;
}

bool ff_vive_dopen_close_decoder(uint64_t stream, uint64_t *status)
{
    *status = codec_close(ffstream(dopen_stream(stream)));
    return true;
}

bool ff_vive_dopen_forget_decoder(uint64_t stream)
{
    ffstream(dopen_stream(stream))->info->found_decoder = 0;
    return true;
}

bool ff_vive_dopen_parser_state(uint64_t stream, uint64_t *parser, uint64_t *current, uint64_t *requested)
{
    AVStream *st = dopen_stream(stream);
    FFStream *sti = ffstream(st);
    *parser = (uintptr_t)sti->parser;
    *current = sti->avctx->codec_id;
    *requested = st->codecpar->codec_id;
    return true;
}

bool ff_vive_dopen_close_parser(uint64_t stream, uint64_t parser)
{
    av_parser_close((AVCodecParserContext *)(uintptr_t)parser);
    ffstream(dopen_stream(stream))->parser = NULL;
    return true;
}

bool ff_vive_dopen_copy_parameters(uint64_t stream, uint64_t *status)
{
    AVStream *st = dopen_stream(stream);
    *status = avcodec_parameters_to_context(ffstream(st)->avctx, st->codecpar);
    return true;
}

bool ff_vive_dopen_publish_parameters(uint64_t stream)
{
    FFStream *sti = ffstream(dopen_stream(stream));
    sti->codec_desc = avcodec_descriptor_get(sti->avctx->codec_id);
    sti->need_context_update = 0;
    return true;
}

bool ff_vive_dopen_h264_enabled(uint64_t *yes)
{
    *yes = CONFIG_H264_DECODER;
    return true;
}

bool ff_vive_dopen_native_h264(uint64_t *codec)
{
    *codec = (uintptr_t)avcodec_find_decoder_by_name("h264");
    return true;
}

bool ff_vive_dopen_find_decoder(uint64_t ctx, uint64_t stream, uint64_t id, uint64_t *codec)
{
    *codec = (uintptr_t)ff_find_decoder(dopen_ctx(ctx), dopen_stream(stream), id);
    return true;
}

bool ff_vive_dopen_codec_fields(uint64_t codec, uint64_t *id, uint64_t *caps)
{
    const AVCodec *c = (const AVCodec *)(uintptr_t)codec;
    *id = c->id;
    *caps = c->capabilities;
    return true;
}

bool ff_vive_dopen_iterate(uint64_t cursor, uint64_t *codec, uint64_t *next)
{
    void *state = (void *)(uintptr_t)cursor;
    *codec = (uintptr_t)av_codec_iterate(&state);
    *next = (uintptr_t)state;
    return true;
}

bool ff_vive_dopen_decodes(uint64_t codec, uint64_t *yes)
{
    *yes = av_codec_is_decoder((const AVCodec *)(uintptr_t)codec);
    return true;
}

bool ff_vive_dopen_codec_parameters(uint64_t stream, uint64_t *id, uint64_t *kind, uint64_t *rate)
{
    const AVCodecParameters *p = dopen_stream(stream)->codecpar;
    *id = p->codec_id;
    *kind = p->codec_type;
    *rate = p->sample_rate;
    return true;
}

bool ff_vive_dopen_overrides(uint64_t ctx, uint64_t *video, uint64_t *audio, uint64_t *subtitle, uint64_t *data)
{
    const AVFormatContext *s = dopen_ctx(ctx);
    *video = s->video_codec_id;
    *audio = s->audio_codec_id;
    *subtitle = s->subtitle_codec_id;
    *data = s->data_codec_id;
    return true;
}

bool ff_vive_dopen_override_id(uint64_t stream, uint64_t id)
{
    dopen_stream(stream)->codecpar->codec_id = id;
    return true;
}

bool ff_vive_dopen_detected(uint64_t stream, uint64_t id, uint64_t kind)
{
    AVStream *st = dopen_stream(stream);
    st->codecpar->codec_id = id;
    st->codecpar->codec_type = kind;
    ffstream(st)->need_context_update = 1;
    return true;
}

bool ff_vive_dopen_request(uint64_t stream, uint64_t *score)
{
    *score = ffstream(dopen_stream(stream))->request_probe;
    return true;
}

bool ff_vive_dopen_probe_format(uint64_t stream, uint64_t *fmt, uint64_t *score)
{
    int result;
    *fmt = (uintptr_t)av_probe_input_format3(&ffstream(dopen_stream(stream))->probe_data, 1, &result);
    *score = result;
    return true;
}

bool ff_vive_dopen_packet_budget(uint64_t stream, uint64_t *packets)
{
    *packets = ffstream(dopen_stream(stream))->probe_packets;
    return true;
}

bool ff_vive_dopen_set_budget(uint64_t stream, uint64_t packets)
{
    ffstream(dopen_stream(stream))->probe_packets = packets;
    return true;
}

bool ff_vive_dopen_probe_size(uint64_t stream, uint64_t *size)
{
    *size = ffstream(dopen_stream(stream))->probe_data.buf_size;
    return true;
}

bool ff_vive_dopen_packet_size(uint64_t pkt, uint64_t *size)
{
    *size = ((const AVPacket *)(uintptr_t)pkt)->size;
    return true;
}

bool ff_vive_dopen_resize_probe(uint64_t stream, uint64_t size, uint64_t *buffer)
{
    *buffer = (uintptr_t)av_realloc(ffstream(dopen_stream(stream))->probe_data.buf, size);
    return true;
}

bool ff_vive_dopen_append_probe(uint64_t stream, uint64_t pkt, uint64_t buffer, uint64_t extent)
{
    AVProbeData *pd = &ffstream(dopen_stream(stream))->probe_data;
    const AVPacket *p = (const AVPacket *)(uintptr_t)pkt;
    pd->buf = (uint8_t *)(uintptr_t)buffer;
    memcpy(pd->buf + pd->buf_size, p->data, p->size);
    pd->buf_size = extent;
    memset(pd->buf + extent, 0, AVPROBE_PADDING_SIZE);
    return true;
}

bool ff_vive_dopen_probe_limit(uint64_t ctx, uint64_t *size, uint64_t *limit)
{
    const AVFormatContext *s = dopen_ctx(ctx);
    *size = ff_fc_internal(dopen_ctx(ctx))->raw_packet_buffer_size;
    *limit = s->probesize;
    return true;
}

bool ff_vive_dopen_finish_probe(uint64_t stream)
{
    FFStream *sti = ffstream(dopen_stream(stream));
    sti->probe_data.buf_size = 0;
    av_freep(&sti->probe_data.buf);
    sti->request_probe = -1;
    return true;
}

bool ff_vive_dopen_log_bad_context(uint64_t ctx)
{
    av_log(NULL, AV_LOG_ERROR, "Input context has not been properly allocated by "
           "avformat_alloc_context() and is not NULL either\n");
    return true;
}

bool ff_vive_dopen_log_custom(uint64_t ctx)
{
    av_log(dopen_ctx(ctx), AV_LOG_WARNING, "Custom AVIOContext makes no sense and "
           "will be ignored with AVFMT_NOFILE format.\n");
    return true;
}

bool ff_vive_dopen_log_whitelist(uint64_t ctx)
{
    av_log(dopen_ctx(ctx), AV_LOG_ERROR, "Format not on whitelist '%s'\n",
           dopen_ctx(ctx)->format_whitelist);
    return true;
}

bool ff_vive_dopen_log_discard(uint64_t ctx)
{
    av_log(dopen_ctx(ctx), AV_LOG_WARNING, "Discarding ID3 tags because more suitable tags were found.\n");
    return true;
}

bool ff_vive_dopen_log_reopen(uint64_t ctx)
{
    av_log(dopen_ctx(ctx), AV_LOG_DEBUG, "Demuxer context update while decoder is open, closing and trying to re-open\n");
    return true;
}

bool ff_vive_dopen_log_probe(uint64_t ctx, uint64_t stream)
{
    AVStream *st = dopen_stream(stream);
    av_log(dopen_ctx(ctx), AV_LOG_DEBUG, "probing stream %d pp:%d\n", st->index, ffstream(st)->probe_packets);
    return true;
}

bool ff_vive_dopen_log_buffer(uint64_t ctx, uint64_t stream)
{
    av_log(dopen_ctx(ctx), AV_LOG_WARNING, "Failed to reallocate probe buffer for stream %d\n",
           dopen_stream(stream)->index);
    return true;
}

bool ff_vive_dopen_log_empty(uint64_t ctx, uint64_t stream)
{
    av_log(dopen_ctx(ctx), AV_LOG_WARNING, "nothing to probe for stream %d\n", dopen_stream(stream)->index);
    return true;
}

bool ff_vive_dopen_log_detection(uint64_t ctx, uint64_t stream, uint64_t fmt, uint64_t score)
{
    AVFormatContext *s = dopen_ctx(ctx);
    FFStream *sti = ffstream(dopen_stream(stream));
    av_log(s, AV_LOG_DEBUG, "Probe with size=%d, packets=%d detected %s with score=%d\n",
           sti->probe_data.buf_size, s->max_probe_packets - sti->probe_packets, dopen_fmt(fmt)->name, (int)score);
    return true;
}

bool ff_vive_dopen_log_probed(uint64_t ctx, uint64_t stream)
{
    av_log(dopen_ctx(ctx), AV_LOG_DEBUG, "probed stream %d\n", dopen_stream(stream)->index);
    return true;
}

bool ff_vive_dopen_log_failed(uint64_t ctx, uint64_t stream)
{
    av_log(dopen_ctx(ctx), AV_LOG_WARNING, "probed stream %d failed\n", dopen_stream(stream)->index);
    return true;
}

int avformat_open_input(AVFormatContext **ps, const char *filename,
                        const AVInputFormat *fmt, AVDictionary **options)
{
    DOpenJob job = { .output = ps, .filename = filename, .format = fmt, .options = options };
    uint64_t status;
    return vive_demux_open_input((uintptr_t)&job, &status) ? (int)status : AVERROR_INVALIDDATA;
}

void avformat_close_input(AVFormatContext **ps)
{
    if (ps && *ps) {
        vive_demux_open_close((uintptr_t)*ps);
        *ps = NULL;
    }
}

static void force_codec_ids(AVFormatContext *s, AVStream *st)
{
    vive_demux_open_force_codec((uintptr_t)s, (uintptr_t)st);
}

static int probe_codec(AVFormatContext *s, AVStream *st, const AVPacket *pkt)
{
    uint64_t status;
    return vive_demux_open_probe_packet((uintptr_t)s, (uintptr_t)st, (uintptr_t)pkt, &status)
           ? (int)status : AVERROR_INVALIDDATA;
}
