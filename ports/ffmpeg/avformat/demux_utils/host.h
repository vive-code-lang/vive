/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "abi.h"

static AVFormatContext *du_ctx(uint64_t h) { return (AVFormatContext *)(uintptr_t)h; }
static AVStream *du_stream(uint64_t h) { return (AVStream *)(uintptr_t)h; }
static AVChapter *du_chapter(uint64_t h) { return (AVChapter *)(uintptr_t)h; }
static AVIOContext *du_io(uint64_t h) { return (AVIOContext *)(uintptr_t)h; }
static AVCodecParameters *du_parameters(uint64_t h) { return (AVCodecParameters *)(uintptr_t)h; }

bool ff_vive_du_parser_get(uint64_t stream, uint64_t *parser)
{
    *parser = (uintptr_t)cffstream(du_stream(stream))->parser;
    return true;
}

bool ff_vive_du_parser_set(uint64_t stream, uint64_t kind)
{
    ffstream(du_stream(stream))->need_parsing = kind;
    return true;
}

bool ff_vive_du_chapter_state(uint64_t ctx, uint64_t *count, uint64_t *monotonic)
{
    AVFormatContext *s = du_ctx(ctx);
    *count = s->nb_chapters;
    *monotonic = ff_fc_internal(s)->chapter_ids_monotonic;
    return true;
}

bool ff_vive_du_set_monotonic(uint64_t ctx, uint64_t value)
{
    ff_fc_internal(du_ctx(ctx))->chapter_ids_monotonic = value;
    return true;
}

bool ff_vive_du_chapter_at(uint64_t ctx, uint64_t ordinal, uint64_t *chapter, uint64_t *id)
{
    const AVChapter *item = du_ctx(ctx)->chapters[ordinal];
    *chapter = (uintptr_t)item;
    *id = item->id;
    return true;
}

bool ff_vive_du_new_chapter(uint64_t *chapter)
{
    *chapter = (uintptr_t)av_mallocz(sizeof(AVChapter));
    return true;
}

bool ff_vive_du_add_chapter(uint64_t ctx, uint64_t chapter, uint64_t *result)
{
    AVFormatContext *s = du_ctx(ctx);
    *result = av_dynarray_add_nofree(&s->chapters, &s->nb_chapters, du_chapter(chapter));
    return true;
}

bool ff_vive_du_free_chapter(uint64_t chapter)
{
    av_free(du_chapter(chapter));
    return true;
}

bool ff_vive_du_chapter_title(uint64_t chapter, uint64_t title)
{
    av_dict_set(&du_chapter(chapter)->metadata, "title", (const char *)(uintptr_t)title, 0);
    return true;
}

bool ff_vive_du_chapter_values(uint64_t chapter, uint64_t id, uint64_t num, uint64_t den,
                               uint64_t start, uint64_t end)
{
    AVChapter *item = du_chapter(chapter);
    item->id = id;
    item->time_base = (AVRational){ (int)num, (int)den };
    item->start = start;
    item->end = end;
    return true;
}

bool ff_vive_du_chapter_error(uint64_t ctx, uint64_t start, uint64_t end)
{
    av_log(du_ctx(ctx), AV_LOG_ERROR, "Chapter end time %"PRId64" before start %"PRId64"\n",
           (int64_t)end, (int64_t)start);
    return true;
}

bool ff_vive_du_stream_count(uint64_t ctx, uint64_t *count)
{
    *count = du_ctx(ctx)->nb_streams;
    return true;
}

bool ff_vive_du_stream_at(uint64_t ctx, uint64_t ordinal, uint64_t *stream)
{
    *stream = (uintptr_t)du_ctx(ctx)->streams[ordinal];
    return true;
}

bool ff_vive_du_stream_id(uint64_t stream, uint64_t *id)
{
    *id = du_stream(stream)->id;
    return true;
}

bool ff_vive_du_picture_state(uint64_t stream, uint64_t *disposition, uint64_t *discard,
                              uint64_t *size)
{
    const AVStream *st = du_stream(stream);
    *disposition = st->disposition;
    *discard = (int)st->discard;
    *size = st->attached_pic.size;
    return true;
}

bool ff_vive_du_picture_warning(uint64_t ctx, uint64_t ordinal)
{
    av_log(du_ctx(ctx), AV_LOG_WARNING, "Attached picture on stream %d has invalid size, ignoring\n",
           (int)ordinal);
    return true;
}

bool ff_vive_du_enqueue(uint64_t ctx, uint64_t stream, uint64_t *result)
{
    *result = avpriv_packet_list_put(&ff_fc_internal(du_ctx(ctx))->raw_packet_buffer,
                                     &du_stream(stream)->attached_pic, av_packet_ref, 0);
    return true;
}

bool ff_vive_du_create_stream(uint64_t ctx, uint64_t *stream)
{
    *stream = (uintptr_t)avformat_new_stream(du_ctx(ctx), NULL);
    return true;
}

bool ff_vive_du_remove_stream(uint64_t ctx, uint64_t stream)
{
    ff_remove_stream(du_ctx(ctx), du_stream(stream));
    return true;
}

bool ff_vive_du_clear_picture(uint64_t stream, uint64_t source)
{
    av_assert1(*(AVBufferRef **)(uintptr_t)source);
    av_packet_unref(&du_stream(stream)->attached_pic);
    return true;
}

bool ff_vive_du_buffer_size(uint64_t source, uint64_t *size)
{
    *size = (*(AVBufferRef **)(uintptr_t)source)->size;
    return true;
}

bool ff_vive_du_take_buffer(uint64_t stream, uint64_t source, uint64_t size)
{
    AVPacket *pkt = &du_stream(stream)->attached_pic;
    AVBufferRef **buf = (AVBufferRef **)(uintptr_t)source;
    pkt->buf = *buf;
    pkt->data = (*buf)->data;
    pkt->size = size;
    *buf = NULL;
    return true;
}

bool ff_vive_du_read_picture(uint64_t io, uint64_t stream, uint64_t size, uint64_t *result)
{
    *result = av_get_packet(du_io(io), &du_stream(stream)->attached_pic, size);
    return true;
}

bool ff_vive_du_mark_picture(uint64_t stream, uint64_t disposition, uint64_t media_type,
                             uint64_t flags)
{
    AVStream *st = du_stream(stream);
    st->disposition |= disposition;
    st->codecpar->codec_type = media_type;
    st->attached_pic.stream_index = st->index;
    st->attached_pic.flags |= flags;
    return true;
}

bool ff_vive_du_side_data(uint64_t packet, uint64_t size, uint64_t *dest)
{
    *dest = (uintptr_t)av_packet_new_side_data((AVPacket *)(uintptr_t)packet, AV_PKT_DATA_PARAM_CHANGE, size);
    return true;
}

bool ff_vive_du_control_state(uint64_t ctx, uint64_t *callback, uint64_t *io)
{
    AVFormatContext *s = du_ctx(ctx);
    *callback = !!ffifmt(s->iformat)->read_set_state;
    *io = (uintptr_t)s->pb;
    return true;
}

bool ff_vive_du_control_play(uint64_t ctx, uint64_t action, uint64_t *result)
{
    AVFormatContext *s = du_ctx(ctx);
    *result = ffifmt(s->iformat)->read_set_state(s, action);
    return true;
}

bool ff_vive_du_io_pause(uint64_t io, uint64_t paused, uint64_t *result)
{
    *result = avio_pause(du_io(io), paused);
    return true;
}

bool ff_vive_du_has_command(uint64_t ctx, uint64_t *callback)
{
    *callback = !!ffifmt(du_ctx(ctx)->iformat)->handle_command;
    return true;
}

bool ff_vive_du_invoke_command(uint64_t ctx, uint64_t direction, uint64_t id, uint64_t payload,
                               uint64_t *result)
{
    AVFormatContext *s = du_ctx(ctx);
    *result = ffifmt(s->iformat)->handle_command(s, direction, id, (void *)(uintptr_t)payload);
    return true;
}

bool ff_vive_du_allocate_extra(uint64_t par, uint64_t size, uint64_t *result, uint64_t *dest)
{
    AVCodecParameters *p = du_parameters(par);
    *result = ff_alloc_extradata(p, size);
    *dest = (uintptr_t)p->extradata;
    return true;
}

bool ff_vive_du_io_read(uint64_t io, uint64_t dest, uint64_t size, uint64_t *result)
{
    *result = ffio_read_size(du_io(io), (uint8_t *)(uintptr_t)dest, size);
    return true;
}

bool ff_vive_du_clear_extra(uint64_t par)
{
    AVCodecParameters *p = du_parameters(par);
    av_freep(&p->extradata);
    p->extradata_size = 0;
    return true;
}

bool ff_vive_du_extra_warning(uint64_t context, uint64_t size)
{
    av_log((void *)(uintptr_t)context, AV_LOG_ERROR, "Failed to read extradata of size %d\n", (int)size);
    return true;
}

bool ff_vive_du_copy(uint64_t dest, const uint8_t *source, size_t length)
{
    memcpy((uint8_t *)(uintptr_t)dest, source, length);
    return true;
}

struct AVCodecParserContext *av_stream_get_parser(const AVStream *st)
{
    uint64_t parser;
    return vive_demux_utils_parser((uintptr_t)st, &parser) ? (struct AVCodecParserContext *)(uintptr_t)parser : NULL;
}

void avpriv_stream_set_need_parsing(AVStream *st, enum AVStreamParseType type)
{
    vive_demux_utils_need_parsing((uintptr_t)st, type);
}

AVChapter *avpriv_new_chapter(AVFormatContext *s, int64_t id, AVRational time_base,
                              int64_t start, int64_t end, const char *title)
{
    uint64_t result;
    return vive_demux_utils_chapter((uintptr_t)s, id, time_base.num, time_base.den,
                                    start, end, (uintptr_t)title, &result) ? du_chapter(result) : NULL;
}

int avformat_queue_attached_pictures(AVFormatContext *s)
{
    uint64_t result;
    return vive_demux_utils_queue_pictures((uintptr_t)s, &result) ? (int)result : AVERROR_INVALIDDATA;
}

int ff_add_attached_pic(AVFormatContext *s, AVStream *st, AVIOContext *pb, AVBufferRef **buf, int size)
{
    uint64_t result;
    return vive_demux_utils_add_picture((uintptr_t)s, (uintptr_t)st, (uintptr_t)pb, (uintptr_t)buf,
                                        size, AV_INPUT_BUFFER_PADDING_SIZE, AVERROR(ENOMEM), &result)
           ? (int)result : AVERROR_INVALIDDATA;
}

int ff_add_param_change(AVPacket *pkt, int32_t channels, uint64_t layout, int32_t rate,
                        int32_t width, int32_t height)
{
    uint8_t payload[16];
    uint64_t size, result;
    if (!vive_demux_utils_encode_change(payload, sizeof(payload), rate, width, height, &size))
        return AVERROR_INVALIDDATA;
    return vive_demux_utils_attach_change((uintptr_t)pkt, payload, size,
                                          AVERROR(EINVAL), AVERROR(ENOMEM), &result)
           ? (int)result : AVERROR_INVALIDDATA;
}

static int du_playback(AVFormatContext *s, int state)
{
    uint64_t result;
    return vive_demux_utils_playback((uintptr_t)s, state, AVERROR(ENOSYS), &result)
           ? (int)result : AVERROR_INVALIDDATA;
}

int av_read_play(AVFormatContext *s) { return du_playback(s, FF_INFMT_STATE_PLAY); }
int av_read_pause(AVFormatContext *s) { return du_playback(s, FF_INFMT_STATE_PAUSE); }

static int du_command(AVFormatContext *s, enum FFInputFormatCommandOption direction,
                      enum AVFormatCommandID id, void *data)
{
    uint64_t result;
    return vive_demux_utils_command((uintptr_t)s, direction, id, (uintptr_t)data, AVERROR(ENOSYS), &result)
           ? (int)result : AVERROR_INVALIDDATA;
}

int avformat_send_command(AVFormatContext *s, enum AVFormatCommandID id, void *data)
{
    return du_command(s, FF_INFMT_COMMAND_SUBMIT, id, data);
}

int avformat_receive_command_reply(AVFormatContext *s, enum AVFormatCommandID id, void **data_out)
{
    return du_command(s, FF_INFMT_COMMAND_GET_REPLY, id, data_out);
}

int ff_generate_avci_extradata(AVStream *st)
{
    AVCodecParameters *par = st->codecpar;
    uint64_t result;
    return vive_demux_utils_avci((uintptr_t)par, par->width, par->field_order, &result)
           ? (int)result : AVERROR_INVALIDDATA;
}

int ff_get_extradata(void *logctx, AVCodecParameters *par, AVIOContext *pb, int size)
{
    uint64_t result;
    return vive_demux_utils_read_extra((uintptr_t)logctx, (uintptr_t)par, (uintptr_t)pb, size, &result)
           ? (int)result : AVERROR_INVALIDDATA;
}

int ff_find_stream_index(const AVFormatContext *s, int id)
{
    uint64_t result;
    return vive_demux_utils_find_stream((uintptr_t)s, id, &result) ? (int)result : -1;
}
