/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/packet_internal.h"
#include "libavformat/avformat_internal.h"
#include "libavformat/demux.h"
#include "libavformat/internal.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/opt.h"

typedef struct {
    int stream, flags;
    int64_t pts, dts, duration;
} Event;

typedef struct {
    const AVClass *class;
    AVDictionary *metadata;
} ReaderOptions;

static const AVOption options[] = {
    { "metadata", "input packet metadata", offsetof(ReaderOptions, metadata),
      AV_OPT_TYPE_DICT, { .str = NULL }, 0, 0, AV_OPT_FLAG_DECODING_PARAM },
    { NULL }
};

static const AVClass option_class = {
    .class_name = "scripted reader", .item_name = av_default_item_name,
    .option = options, .version = LIBAVUTIL_VERSION_INT
};

typedef struct {
    const Event *events;
    unsigned count, cursor;
    int io_error, wrap, chunks, trim, skip, discard, generic;
    int fail_codec, fail_copy, cap_alloc;
    enum AVStreamParseType parse;
    enum AVCodecID codec;
    const uint8_t *file;
    size_t size, offset;
} Script;

static void require(int ok)
{
    if (!ok) exit(2);
}

static int describe(AVFormatContext *s)
{
    Script *state = s->opaque;
    for (int i = 0; i < (state->file ? 1 : 2); ++i) {
        AVStream *st = avformat_new_stream(s, NULL);
        if (!st) return AVERROR(ENOMEM);
        st->codecpar->codec_id = state->codec;
        st->codecpar->codec_type = state->codec == AV_CODEC_ID_THEORA ? AVMEDIA_TYPE_VIDEO : AVMEDIA_TYPE_AUDIO;
        st->codecpar->sample_rate = 1000;
        av_channel_layout_default(&st->codecpar->ch_layout, 1);
        avpriv_set_pts_info(st, state->wrap ? state->wrap : 64, 1, 1000);
        ffstream(st)->need_parsing = state->parse;
        ffstream(st)->skip_to_keyframe = state->skip;
        if (state->trim) {
            ffstream(st)->start_skip_samples = state->trim == 2 ? INT64_C(0x80000004) : 3;
            ffstream(st)->first_discard_sample = 15;
            ffstream(st)->last_discard_sample = 30;
        }
        if (state->discard) st->discard = AVDISCARD_ALL;
    }
    return 0;
}

static int scripted_packet(AVFormatContext *s, AVPacket *pkt)
{
    Script *r = s->opaque;
    unsigned i = r->cursor++;
    if (r->file) {
        if (r->offset == r->size) {
            printf("source[%u] eof\n", i);
            return AVERROR_EOF;
        }
        size_t left = r->size - r->offset;
        size_t take = r->chunks ? FFMIN(left, 97 + i % 5 * 71) : left;
        require(av_new_packet(pkt, take) == 0);
        memcpy(pkt->data, r->file + r->offset, take);
        pkt->pts = pkt->dts = 200 + i * 20;
        pkt->pos = r->offset;
        pkt->duration = 12;
        pkt->flags = i == 0 ? AV_PKT_FLAG_KEY : AV_PKT_FLAG_DISCARD;
        uint8_t *tag = av_packet_new_side_data(pkt, AV_PKT_DATA_STRINGS_METADATA, 3);
        require(tag != NULL);
        tag[0] = i; tag[1] = 0x59; tag[2] = 0x2f;
        if (i == 0) {
            uint8_t *extra = av_packet_new_side_data(pkt, AV_PKT_DATA_NEW_EXTRADATA, 2);
            require(extra != NULL);
            extra[0] = extra[1] = 0;
        }
        r->offset += take;
        printf("source[%u] offset=%"PRId64" took=%zu\n", i, pkt->pos, take);
    } else {
        if (i >= r->count) {
            printf("source[%u] eof\n", i);
            return AVERROR_EOF;
        }
        Event e = r->events[i];
        if (e.stream < 0) {
            printf("source[%u] again\n", i);
            return AVERROR(EAGAIN);
        }
        require(av_new_packet(pkt, r->codec == AV_CODEC_ID_THEORA ? 0 : 3) == 0);
        for (int j = 0; j < pkt->size; j++) pkt->data[j] = i + 3 * j;
        pkt->stream_index = e.stream;
        pkt->pts = e.pts;
        pkt->dts = e.dts;
        pkt->pos = i * 100 + 7;
        pkt->duration = e.duration;
        pkt->flags = e.flags;
        printf("source[%u] st=%d pts=%"PRId64" dts=%"PRId64"\n", i, e.stream, e.pts, e.dts);
    }
    if (i == 0) {
        ReaderOptions *priv = s->priv_data;
        av_dict_set(&priv->metadata, "artist", "packet artist", 0);
        if (r->fail_codec || r->fail_copy) {
            AVStream *st = s->streams[0];
            ffstream(st)->need_context_update = 1;
            if (r->fail_copy) {
                st->codecpar->extradata_size = 16;
                st->codecpar->extradata = av_mallocz(16 + AV_INPUT_BUFFER_PADDING_SIZE);
                require(st->codecpar->extradata != NULL);
            }
        }
        if (r->cap_alloc)
            av_max_alloc(1);
    }
    return 0;
}

static int queue_length(const PacketList *list)
{
    int count = 0;
    for (PacketListEntry *e = list->head; e; e = e->next) ++count;
    return count;
}

static void dump_packet(const AVPacket *pkt)
{
    printf(" packet st=%d pts=%"PRId64" dts=%"PRId64" duration=%"PRId64" pos=%"PRId64
           " flags=%d ref=%d size=%d data=", pkt->stream_index, pkt->pts, pkt->dts, pkt->duration,
           pkt->pos, pkt->flags, !!pkt->buf, pkt->size);
    if (pkt->size > 0)
        fwrite(pkt->data, 1, pkt->size, stdout);
    printf("\n");
    for (int i = 0; i < pkt->side_data_elems; i++) {
        const AVPacketSideData *sd = &pkt->side_data[i];
        printf(" side %d %zu ", sd->type, sd->size);
        for (size_t j = 0; j < sd->size; j++) printf("%02x", sd->data[j]);
        printf("\n");
    }
}

static void run(const char *name, Script script, int flags)
{
    FFInputFormat format = {
        .p.name = "scripted", .p.flags = AVFMT_NOFILE | (script.generic ? AVFMT_GENERIC_INDEX : 0),
        .p.priv_class = &option_class, .priv_data_size = sizeof(ReaderOptions),
        .read_header = describe, .read_packet = scripted_packet,
    };
    AVFormatContext *s = avformat_alloc_context();
    AVPacket *pkt = av_packet_alloc();
    AVIOContext *io = NULL;
    require(s && pkt);
    s->opaque = &script;
    s->flags |= flags;
    printf("case %s\n", name);
    require(avformat_open_input(&s, "", &format.p, NULL) == 0);
    if (script.io_error) {
        io = avio_alloc_context(av_malloc(32), 32, 0, NULL, NULL, NULL, NULL);
        require(io && io->buffer);
        s->pb = io;
        s->flags |= AVFMT_FLAG_CUSTOM_IO;
        io->error = script.io_error;
    }
    if (script.fail_codec) {
        FFStream *sti = ffstream(s->streams[0]);
        require(avcodec_open2(sti->avctx, avcodec_find_decoder(script.codec), NULL) == 0);
        sti->info->found_decoder = 1;
    }
    for (;;) {
        int status = av_read_frame(s, pkt);
        if (script.cap_alloc) av_max_alloc(SIZE_MAX);
        FormatContextInternal *fci = ff_fc_internal(s);
        printf("result %d buffer=%d parsed=%d metadata=%d events=%d\n", status,
               queue_length(&fci->fc.packet_buffer), queue_length(&fci->parse_queue),
               !!av_dict_get(s->metadata, "artist", NULL, 0), s->event_flags);
        dump_packet(pkt);
        av_packet_unref(pkt);
        for (int i = 0; i < s->nb_streams; ++i) {
            AVStream *st = s->streams[i];
            FFStream *sti = ffstream(st);
            printf(" state %d parser=%d mode=%d skip=%d wait=%d dirty=%d open=%d index=%d stream_events=%d\n",
                   i, !!sti->parser, sti->need_parsing, sti->skip_samples, sti->skip_to_keyframe,
                   sti->need_context_update, avcodec_is_open(sti->avctx),
                   avformat_index_get_entries_count(st), st->event_flags);
        }
        if (status < 0 && status != AVERROR(EAGAIN)) break;
    }
    avformat_close_input(&s);
    if (io) { av_freep(&io->buffer); avio_context_free(&io); }
    av_packet_free(&pkt);
}

static void real_media(const char *name, int genpts)
{
    AVFormatContext *s = avformat_alloc_context();
    AVPacket *pkt = av_packet_alloc();
    s->flags |= genpts ? AVFMT_FLAG_GENPTS : 0;
    require(avformat_open_input(&s, name, NULL, NULL) == 0);
    require(avformat_find_stream_info(s, NULL) >= 0);
    unsigned count = 0;
    for (; count < 64; ++count) {
        int ret = av_read_frame(s, pkt);
        printf("result %d\n", ret);
        if (ret < 0) break;
        dump_packet(pkt);
        av_packet_unref(pkt);
    }
    printf("read %u\n", count);
    av_packet_free(&pkt);
    avformat_close_input(&s);
}

int main(int argc, char **argv)
{
    av_log_set_level(AV_LOG_QUIET);
    if (argc == 4 && !strcmp(argv[1], "media")) {
        real_media(argv[2], atoi(argv[3]));
        return 0;
    }
    require(argc == 2);
    static const Event order[] = {
        {0,1,AV_NOPTS_VALUE,1,4}, {1,1,AV_NOPTS_VALUE,18,4}, {-1,0,0,0,0},
        {0,0,2,2,4}, {1,1,25,19,4}, {0,1,7,3,4}, {0,0,AV_NOPTS_VALUE,4,6},
        {1,0,AV_NOPTS_VALUE,AV_NOPTS_VALUE,5}
    };
    static const Event wrapped[] = {
        {0,1,AV_NOPTS_VALUE,253,4}, {0,0,3,3,1}, {0,1,11,6,1}
    };
    static const Event samples[] = {
        {0,0,0,0,12}, {0,1,12,12,12}, {0,1,24,24,12},
        {0,0,RELATIVE_TS_BASE,RELATIVE_TS_BASE,8}
    };
    Script script = { .events = order, .count = FF_ARRAY_ELEMS(order), .generic = 1, .codec = AV_CODEC_ID_PCM_U8 };
    int plain = AVFMT_FLAG_NOFILLIN;
    run("packet order", script, plain);
    run("reordered PTS + EAGAIN + EOF", script, plain | AVFMT_FLAG_GENPTS);
    script.discard = 1;
    run("discarded stream releases unresolved PTS", script, plain | AVFMT_FLAG_GENPTS);
    script = (Script){ .events = wrapped, .count = FF_ARRAY_ELEMS(wrapped), .codec = AV_CODEC_ID_PCM_U8, .wrap = 8 };
    run("8 bit modular PTS", script, plain | AVFMT_FLAG_GENPTS);
    script = (Script){ .events = samples, .count = FF_ARRAY_ELEMS(samples), .generic = 1, .codec = AV_CODEC_ID_PCM_U8, .trim = 1 };
    run("sample trimming and relative timestamps", script, plain);
    script.trim = 2;
    run("skip count narrows to negative", script, plain);
    script.trim = 0; script.skip = 1;
    run("skip to key", script, plain);
    script.skip = 0; script.parse = AVSTREAM_PARSE_FULL;
    run("missing parser", script, plain);
    script.parse = 0; script.io_error = AVERROR(EIO);
    run("EOF reports IO error", script, plain);
    script.io_error = AVERROR(EAGAIN);
    run("EOF retains temporary IO error", script, plain);
    script.io_error = 0; script.cap_alloc = 1; script.fail_codec = 1;
    run("decoder allocation retains failed packet", script, plain);
    script.fail_codec = 0; script.fail_copy = 1;
    run("parameter allocation releases failed packet", script, plain);
    script.fail_copy = 0;
    run("GENPTS queue allocation releases failed packet", script, plain | AVFMT_FLAG_GENPTS);
    script = (Script){ .events = samples, .count = 1, .codec = AV_CODEC_ID_THEORA, .parse = AVSTREAM_PARSE_HEADERS };
    run("empty Theora frame", script, plain);
    FILE *fp = fopen(argv[1], "rb");
    require(fp != NULL);
    require(fseek(fp, 0, SEEK_END) == 0);
    long size = ftell(fp);
    require(size > 0 && fseek(fp, 0, SEEK_SET) == 0);
    uint8_t *data = av_malloc(size);
    require(data && fread(data, 1, size, fp) == size);
    fclose(fp);
    script = (Script){ .codec = AV_CODEC_ID_MP2, .file = data, .size = size, .parse = AVSTREAM_PARSE_FULL };
    run("one packet many frames with side data", script, plain);
    script.chunks = 1;
    run("fragmented frames and parser flush", script, plain);
    script.discard = 1;
    run("discard parsed stream", script, plain);
    av_free(data);
    return 0;
}
