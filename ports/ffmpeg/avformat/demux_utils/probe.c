/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <errno.h>
#include <inttypes.h>
#include <limits.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/packet_internal.h"
#include "libavformat/avformat_internal.h"
#include "libavformat/demux.h"
#include "libavformat/internal.h"
#include "libavutil/buffer.h"
#include "libavutil/mem.h"

static void bytes(const uint8_t *p, int n)
{
    for (int i = 0; i < n; i++) printf("%02x", p[i]);
}

static void log_message(void *ctx, int level, const char *fmt, va_list ap)
{
    if (level <= AV_LOG_WARNING) vfprintf(stderr, fmt, ap);
}

static void chapter(AVFormatContext *s, int64_t id, int64_t start, int64_t end,
                    const char *title, int max_alloc)
{
    av_max_alloc(max_alloc);
    AVChapter *result = avpriv_new_chapter(s, id, (AVRational){1, 10 + s->nb_chapters}, start, end, title);
    av_max_alloc(INT_MAX);
    int matched = -1;
    for (unsigned i = 0; i < s->nb_chapters; i++)
        if (s->chapters[i] == result) matched = i;
    printf("chapter %"PRId64" returned %d monotonic %d count %u", id, matched,
           ff_fc_internal(s)->chapter_ids_monotonic, s->nb_chapters);
    for (unsigned i = 0; i < s->nb_chapters; i++) {
        const AVChapter *c = s->chapters[i];
        const AVDictionaryEntry *tag = av_dict_get(c->metadata, "title", NULL, 0);
        printf(" [%"PRId64"@%d/%d %"PRId64",%"PRId64" %s]", c->id,
               c->time_base.num, c->time_base.den, c->start, c->end, tag ? tag->value : "-");
    }
    puts("");
}

static void chapters(void)
{
    AVFormatContext *s = avformat_alloc_context();
    chapter(s, 7, 9, 2, "invalid", INT_MAX);
    chapter(s, 7, -4, AV_NOPTS_VALUE, "first", 1);
    chapter(s, 7, -4, AV_NOPTS_VALUE, "first", INT_MAX);
    chapter(s, 21, 4, 10, "second", INT_MAX);
    chapter(s, -2, 11, 11, "third", INT_MAX);
    s->chapters[2]->id = 7;
    chapter(s, 7, 12, 18, "replace last matching chapter", INT_MAX);
    chapter(s, 7, 18, 90, NULL, INT_MAX);
    char large[512];
    memset(large, 'x', sizeof(large) - 1);
    large[sizeof(large) - 1] = 0;
    chapter(s, INT64_MIN, INT64_MIN, INT64_MAX, large, 96);
    for (int i = 4; i < 8; i++) chapter(s, i + 50, i, i + 1, NULL, INT_MAX);
    chapter(s, 81, 5, 10, NULL, 64);
    chapter(s, 81, 6, 10, "can retry", INT_MAX);
    avformat_free_context(s);
}

typedef struct Input { int size, pos, stop; } Input;

static int read_bytes(void *opaque, uint8_t *buf, int len)
{
    Input *in = opaque;
    int n = FFMIN(in->size - in->pos, len);
    if (!n) return in->stop;
    for (int i = 0; i < n; i++) buf[i] = (in->pos++ * 37 + 5) & 255;
    return n;
}

static AVIOContext *open_io(Input *in)
{
    return avio_alloc_context(av_malloc(7), 7, 0, in, read_bytes, NULL, NULL);
}

static void close_io(AVIOContext **pb)
{
    av_freep(&(*pb)->buffer);
    avio_context_free(pb);
}

static void packet(const AVPacket *p)
{
    printf("%d/%d/%x/%"PRId64"/", p->stream_index, p->size, p->flags, p->pos);
    bytes(p->data, p->size);
}

static void pictures(void)
{
    for (int mode = 0; mode < 11; mode++) {
        AVFormatContext *s = avformat_alloc_context();
        AVStream *existing = mode & 1 ? avformat_new_stream(s, NULL) : NULL;
        const int transfer = mode <= 4;
        Input in = { mode == 7 || mode == 8 ? 0 : mode == 9 ? 3 : 14, 0,
                     mode == 7 ? AVERROR(EIO) : AVERROR_EOF };
        AVIOContext *pb = open_io(&in);
        AVBufferRef *ref = NULL, *original = NULL, *old = NULL;
        if (existing) {
            existing->disposition = AV_DISPOSITION_DEFAULT;
            existing->codecpar->codec_type = AVMEDIA_TYPE_DATA;
        }
        if (transfer) {
            original = ref = av_buffer_allocz(mode == 3 ? 4 : AV_INPUT_BUFFER_PADDING_SIZE + 9);
            for (int i = 0; i < 4; i++) ref->data[i] = 0xc0 + i;
            if (existing) {
                av_new_packet(&existing->attached_pic, 1);
                old = av_buffer_ref(existing->attached_pic.buf);
            }
        }
        av_max_alloc(mode == 4 || mode == 10 ? 1 : INT_MAX);
        int result = ff_add_attached_pic(s, existing, pb, transfer ? &ref : NULL, 9);
        av_max_alloc(INT_MAX);
        printf("picture %d result %d count %u ref-owned %d old-refs %d io %"PRId64,
               mode, result, s->nb_streams, !!ref, old ? av_buffer_get_ref_count(old) : 0, avio_tell(pb));
        if (s->nb_streams) {
            AVStream *st = s->streams[0];
            printf(" disposition %x media %d moved %d ", st->disposition,
                   st->codecpar->codec_type, transfer && st->attached_pic.buf == original);
            packet(&st->attached_pic);
        }
        puts("");
        av_buffer_unref(&old);
        av_buffer_unref(&ref);
        close_io(&pb);
        avformat_free_context(s);
    }
}

static void queue(void)
{
    for (int mode = 0; mode < 3; mode++) {
        AVFormatContext *s = avformat_alloc_context();
        for (int i = 0; i < 5; i++) {
            AVStream *st = avformat_new_stream(s, NULL);
            st->disposition = i != 1 ? AV_DISPOSITION_ATTACHED_PIC : 0;
            if (i == 3) st->discard = AVDISCARD_ALL;
            if (i == 2) continue;
            AVPacket *p = &st->attached_pic;
            av_new_packet(p, 2);
            p->data[0] = i; p->data[1] = 21;
            p->stream_index = i;
            if (i == 4)
                memset(av_packet_new_side_data(p, AV_PKT_DATA_STRINGS_METADATA, 512), 0, 512);
        }
        av_max_alloc(mode == 1 ? 1 : mode == 2 ? 256 : INT_MAX);
        int result = avformat_queue_attached_pictures(s);
        av_max_alloc(INT_MAX);
        PacketList *q = &ff_fc_internal(s)->raw_packet_buffer;
        printf("queue %d result %d", mode, result);
        for (PacketListEntry *e = q->head; e; e = e->next) {
            printf(" item ");
            packet(&e->pkt);
            printf(" sides %d tail %d", e->pkt.side_data_elems, q->tail == e);
        }
        puts("");
        avformat_free_context(s);
    }
}

static void parameters(void)
{
    AVPacket *p = av_packet_alloc();
    printf("parameters null %d\n", ff_add_param_change(NULL, -8, UINT64_MAX, 2, 3, 4));
    for (int i = 0; i < 9; i++) {
        av_max_alloc(i == 8 ? 1 : INT_MAX);
        int r = ff_add_param_change(p, i, UINT64_MAX, i & 1 ? -48000 : 0,
                                    i & 2 ? 1920 : 0, i & 4 ? INT_MIN : 0);
        av_max_alloc(INT_MAX);
        size_t n = 0;
        const uint8_t *data = av_packet_get_side_data(p, AV_PKT_DATA_PARAM_CHANGE, &n);
        printf("parameters %d result %d sides %d bytes %zu ", i, r, p->side_data_elems, n);
        bytes(data, n);
        puts("");
    }
    av_packet_free(&p);
}

typedef struct Controls { int calls, payload; } Controls;

static int format_state(AVFormatContext *s, enum FFInputFormatStreamState state)
{
    Controls *c = s->opaque;
    c->calls++;
    printf("format-state %d ", state);
    return state == FF_INFMT_STATE_PLAY ? 17 : AVERROR(EAGAIN);
}

static int io_state(void *opaque, int pause)
{
    Controls *c = opaque;
    c->calls++;
    printf("io-state %d ", pause);
    return pause ? 7 : AVERROR(EIO);
}

static int command(AVFormatContext *s, enum FFInputFormatCommandOption op,
                   enum AVFormatCommandID id, void *data)
{
    Controls *c = s->opaque;
    c->calls++;
    printf("format-command %d/%d/%d ", op, id, !!data);
    if (id != AVFORMAT_COMMAND_RTSP_SET_PARAMETER) return AVERROR(ENOTSUP);
    if (!data) return AVERROR(EINVAL);
    if (op == FF_INFMT_COMMAND_GET_REPLY) *(void **)data = &c->payload;
    else c->payload = *(int *)data;
    return 11 + op;
}

static void dispatch(void)
{
    for (int mode = 0; mode < 4; mode++) {
        Controls c = {0};
        FFInputFormat fmt = { .read_set_state = (mode & 2) ? format_state : NULL,
                              .handle_command = (mode & 2) ? command : NULL };
        AVFormatContext *s = avformat_alloc_context();
        s->iformat = &fmt.p;
        s->opaque = &c;
        if (mode & 1) {
            s->pb = avio_alloc_context(av_malloc(8), 8, 0, &c, NULL, NULL, NULL);
            s->pb->read_pause = io_state;
        }
        int arg = 43;
        void *reply = NULL;
        printf("dispatch %d ", mode);
        int play = av_read_play(s);
        int pause = av_read_pause(s);
        int send = avformat_send_command(s, AVFORMAT_COMMAND_RTSP_SET_PARAMETER, &arg);
        int get = avformat_receive_command_reply(s, AVFORMAT_COMMAND_RTSP_SET_PARAMETER, &reply);
        int unknown = avformat_send_command(s, (enum AVFormatCommandID)9, &arg);
        int empty = avformat_receive_command_reply(s, AVFORMAT_COMMAND_RTSP_SET_PARAMETER, NULL);
        printf("results %d %d %d %d %d %d reply %d payload %d calls %d\n",
               play, pause, send, get, unknown, empty, reply == &c.payload, c.payload, c.calls);
        if (s->pb) close_io(&s->pb);
        avformat_free_context(s);
    }
}

static void extradata(const AVCodecParameters *par)
{
    printf(" present %d size %d bytes ", !!par->extradata, par->extradata_size);
    if (par->extradata) {
        bytes(par->extradata, par->extradata_size);
        printf(" pad ");
        bytes(par->extradata + par->extradata_size, AV_INPUT_BUFFER_PADDING_SIZE);
    }
    puts("");
}

static void codec_data(void)
{
    AVFormatContext *s = avformat_alloc_context();
    AVStream *st = avformat_new_stream(s, NULL);
    AVCodecParameters *par = st->codecpar;
    const int widths[] = {1920, 1440, 1280, 960, 720, INT_MIN};
    for (unsigned w = 0; w < FF_ARRAY_ELEMS(widths); w++)
        for (int field = AV_FIELD_UNKNOWN; field <= AV_FIELD_BT; field++) {
            par->width = widths[w];
            par->field_order = field;
            int r = ff_generate_avci_extradata(st);
            printf("avci %d/%d result %d", widths[w], field, r);
            extradata(par);
        }
    par->width = 1920;
    av_max_alloc(1);
    int r = ff_generate_avci_extradata(st);
    av_max_alloc(INT_MAX);
    printf("avci oom %d", r);
    extradata(par);
    const int wanted[] = {9, 10, 18, 0, -1, INT_MAX, 9, 9, 9};
    const int have[] = {15, 10, 7, 3, 9, 4, 0, 0, 13};
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(wanted); i++) {
        av_freep(&par->extradata);
        par->extradata = av_mallocz(AV_INPUT_BUFFER_PADDING_SIZE + 1);
        par->extradata_size = 1;
        par->extradata[0] = 0x81;
        Input in = {have[i], 0, i == 7 ? AVERROR(EIO) : AVERROR_EOF};
        AVIOContext *pb = open_io(&in);
        av_max_alloc(i == 8 ? 1 : INT_MAX);
        r = ff_get_extradata(s, par, pb, wanted[i]);
        av_max_alloc(INT_MAX);
        printf("extra %u result %d io %"PRId64" input %d", i, r, avio_tell(pb), in.pos);
        extradata(par);
        close_io(&pb);
    }
    avformat_free_context(s);
}

static void streams(void)
{
    AVFormatContext *s = avformat_alloc_context();
    const int ids[] = {INT_MIN, 11, 11, -3};
    printf("streams empty %d\n", ff_find_stream_index(s, 11));
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(ids); i++) {
        AVStream *st = avformat_new_stream(s, NULL);
        st->id = ids[i];
        if (i == 1) ffstream(st)->parser = av_parser_init(AV_CODEC_ID_FLAC);
        avpriv_stream_set_need_parsing(st, i % 2 ? AVSTREAM_PARSE_TIMESTAMPS : AVSTREAM_PARSE_NONE);
        printf("stream %u id %d match %d mode %d present %d parser-same %d\n",
               i, st->id, ff_find_stream_index(s, st->id), ffstream(st)->need_parsing,
               !!av_stream_get_parser(st), av_stream_get_parser(st) == ffstream(st)->parser);
    }
    printf("streams missing %d\n", ff_find_stream_index(s, INT_MAX));
    avformat_free_context(s);
}

int main(void)
{
    av_log_set_callback(log_message);
    chapters();
    pictures();
    queue();
    parameters();
    dispatch();
    codec_data();
    streams();
    return 0;
}
