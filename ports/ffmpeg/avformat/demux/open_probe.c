/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdarg.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "libavcodec/avcodec.h"
#include "libavcodec/codec_desc.h"
#include "libavformat/avformat.h"
#include "libavformat/avformat_internal.h"
#include "libavformat/demux.h"
#include "libavformat/internal.h"
#include "libavutil/avstring.h"
#include "libavutil/opt.h"

typedef struct {
    const AVClass *class;
    int ordinal;
} Private;

static const AVOption private_options[] = {
    { "ordinal", "", offsetof(Private, ordinal), AV_OPT_TYPE_INT,
      { .i64 = 3 }, 0, 9, AV_OPT_FLAG_DECODING_PARAM },
    { NULL }
};

static const AVClass private_class = {
    .class_name = "open-probe",
    .item_name = av_default_item_name,
    .option = private_options,
    .version = LIBAVUTIL_VERSION_INT,
};

enum {
    CUSTOM = 1, NOFILE = 2, CLEANUP = 4, FAIL_HEADER = 8, FAIL_IO = 16,
    BAD_PRIVATE = 32, BAD_GLOBAL = 64, DENIED = 128, ID3 = 256,
    METADATA = 512, SKIP = 1024, NEEDNUMBER = 2048, CLEAR_PB = 4096,
    NO_HEADER = 8192, FAIL_ALLOC = 16384, FAIL_AFTER_HEADER = 32768,
    ATTACH_PACKET = 65536, OPEN_DECODER = 131072,
};

typedef struct {
    int flags, io_closes, request, packets, rate;
    enum AVCodecID initial, forced;
    enum AVMediaType media;
} State;

static void bytes(const uint8_t *data, size_t size)
{
    for (size_t i = 0; i < size; i++)
        printf("%02x", data[i]);
}

static void dictionary(const char *name, const AVDictionary *dict)
{
    const AVDictionaryEntry *entry = NULL;
    printf("%s", name);
    while ((entry = av_dict_iterate(dict, entry)))
        printf(" %s=%s", entry->key, entry->value);
    putchar('\n');
}

static const char *string_or_dash(const char *s)
{
    return s ? s : "-";
}

static void probe_log(void *ctx, int level, const char *format, va_list args)
{
    if (!strncmp(format, "probing stream", 14) ||
        !strncmp(format, "Probe with size", 15) ||
        !strncmp(format, "probed stream", 13) ||
        !strncmp(format, "nothing to probe", 16) ||
        !strncmp(format, "Failed to reallocate probe", 26) ||
        !strncmp(format, "Discarding ID3", 14) ||
        !strncmp(format, "Custom AVIOContext", 18) ||
        !strncmp(format, "Format not on whitelist", 23) ||
        !strncmp(format, "Input context has not", 21)) {
        printf("log %d ", level);
        vprintf(format, args);
    }
}

static int open_io(AVFormatContext *s, AVIOContext **io, const char *url,
                   int flags, AVDictionary **opts)
{
    State *state = s->opaque;
    printf("io_open flags=%d custom=%d\n", flags, !!(s->flags & AVFMT_FLAG_CUSTOM_IO));
    dictionary("io options", opts ? *opts : NULL);
    if (state->flags & FAIL_IO)
        return AVERROR(EIO);
    return avio_open2(io, url, flags, NULL, opts);
}

static int close_io(AVFormatContext *s, AVIOContext *io)
{
    State *state = s->opaque;
    printf("io_close pos=%"PRId64" matches-context=%d\n", avio_tell(io), io == s->pb);
    state->io_closes++;
    return avio_close(io);
}

static int header(AVFormatContext *s)
{
    State *state = s->opaque;
    Private *priv = s->priv_data;
    printf("header ordinal=%d pos=%"PRId64" score=%d white=%s black=%s\n",
           priv->ordinal, s->pb ? avio_tell(s->pb) : -1, s->probe_score,
           string_or_dash(s->protocol_whitelist), string_or_dash(s->protocol_blacklist));
    if (state->flags & FAIL_HEADER)
        return AVERROR(ENOSPC);
    if (state->flags & METADATA)
        av_dict_set(&s->metadata, "title", "header wins", 0);
    AVStream *st = avformat_new_stream(s, NULL);
    if (!st)
        return AVERROR(ENOMEM);
    st->codecpar->codec_type = state->media;
    st->codecpar->codec_id = state->initial;
    st->codecpar->sample_rate = state->rate;
    st->time_base = (AVRational){ 1, 44100 };
    FFStream *sti = ffstream(st);
    sti->request_probe = state->request;
    sti->probe_packets = state->packets;
    if (state->flags & OPEN_DECODER) {
        if (avcodec_open2(sti->avctx, avcodec_find_decoder(AV_CODEC_ID_AAC), NULL) < 0)
            exit(2);
        sti->parser = av_parser_init(AV_CODEC_ID_AAC);
        sti->info->found_decoder = 1;
        sti->need_context_update = 1;
    }
    if (state->flags & ATTACH_PACKET) {
        st->disposition |= AV_DISPOSITION_ATTACHED_PIC;
        if (av_new_packet(&st->attached_pic, 1) < 0) exit(2);
        st->attached_pic.data[0] = 0x80;
    }
    if (state->flags & FAIL_AFTER_HEADER)
        av_max_alloc(1);
    return 0;
}

static int eof_packet(AVFormatContext *s, AVPacket *pkt)
{
    puts("read_packet EOF");
    return AVERROR_EOF;
}

static int close_format(AVFormatContext *s)
{
    State *state = s->opaque;
    printf("read_close streams=%u pb=%d\n", s->nb_streams, !!s->pb);
    if (state->flags & CLEAR_PB)
        s->pb = NULL;
    return 0;
}

static FFInputFormat input(State *state)
{
    return (FFInputFormat) {
        .p.name = "open-test", .p.priv_class = &private_class,
        .p.flags = (state->flags & NOFILE ? AVFMT_NOFILE : 0) |
                   (state->flags & NEEDNUMBER ? AVFMT_NEEDNUMBER : 0),
        .flags_internal = (state->flags & CLEANUP ? FF_INFMT_FLAG_INIT_CLEANUP : 0) |
                          (state->flags & ID3 ? FF_INFMT_FLAG_ID3V2_AUTO : 0),
        .priv_data_size = sizeof(Private),
        .read_header = state->flags & NO_HEADER ? NULL : header,
        .read_close = close_format, .read_packet = eof_packet,
    };
}

static AVFormatContext *context(State *state)
{
    AVFormatContext *s = avformat_alloc_context();
    if (!s)
        exit(2);
    s->opaque = state;
    s->io_open = open_io;
    s->io_close2 = close_io;
    return s;
}

static void stream(const AVStream *st)
{
    const FFStream *sti = cffstream(st);
    printf("st %d codec=%d type=%d rate=%d request=%d left=%d probe_bytes=%d update=%d"
           " ctx_codec=%d descriptor=%d parser=%d decoder_open=%d found=%d disposition=%d picture=%d ",
           st->index, st->codecpar->codec_id, st->codecpar->codec_type,
           st->codecpar->sample_rate, sti->request_probe, sti->probe_packets,
           sti->probe_data.buf_size, sti->need_context_update, sti->avctx->codec_id,
           sti->codec_desc ? sti->codec_desc->id : 0, !!sti->parser, avcodec_is_open(sti->avctx),
           sti->info ? sti->info->found_decoder : -1, st->disposition, st->attached_pic.size);
    bytes(st->attached_pic.data, st->attached_pic.size);
    putchar('\n');
    dictionary("stream tags", st->metadata);
}

static void open_result(const AVFormatContext *s)
{
    printf("opened format=%s streams=%u chapters=%u score=%d custom=%d offset=%"PRId64
           " raw_bytes=%"PRId64" duration=%"PRId64" start=%"PRId64"\n",
           s->iformat->name, s->nb_streams, s->nb_chapters, s->probe_score,
           !!(s->flags & AVFMT_FLAG_CUSTOM_IO), ffformatcontext((AVFormatContext *)s)->data_offset,
           (int64_t)ff_fc_internal((AVFormatContext *)s)->raw_packet_buffer_size, s->duration, s->start_time);
    dictionary("format tags", s->metadata);
    for (unsigned i = 0; i < s->nb_chapters; i++) {
        AVChapter *ch = s->chapters[i];
        printf("chapter %"PRId64" %"PRId64" %"PRId64" %d/%d\n",
               ch->id, ch->start, ch->end, ch->time_base.num, ch->time_base.den);
        dictionary("chapter tags", ch->metadata);
    }
    for (unsigned i = 0; i < s->nb_streams; i++)
        stream(s->streams[i]);
}

static void packet_history(AVFormatContext *s, int count)
{
    AVPacket *pkt = av_packet_alloc();
    for (int i = 0; i < count; i++) {
        int ret = av_read_frame(s, pkt);
        printf("read=%d", ret);
        if (ret >= 0) {
            printf(" st=%d pos=%"PRId64" pts=%"PRId64" dts=%"PRId64" duration=%"PRId64" flags=%d size=%d ",
                   pkt->stream_index, pkt->pos, pkt->pts, pkt->dts, pkt->duration, pkt->flags, pkt->size);
            bytes(pkt->data, pkt->size);
        }
        putchar('\n');
        av_packet_unref(pkt);
        if (ret < 0)
            break;
    }
    av_packet_free(&pkt);
}

static void lifecycle(const char *name, const char *path, int flags)
{
    printf("case %s\n", name);
    State state = { .flags = flags, .media = AVMEDIA_TYPE_AUDIO,
                    .initial = AV_CODEC_ID_PCM_U8, .rate = 11025 };
    FFInputFormat fmt = input(&state);
    AVFormatContext *s = context(&state);
    AVIOContext *borrowed = NULL;
    AVDictionary *opts = NULL;
    av_dict_set(&opts, "keep", "unclaimed", 0);
    av_dict_set(&opts, "ordinal", flags & BAD_PRIVATE ? "12" : "7", 0);
    if (flags & BAD_GLOBAL) av_dict_set(&opts, "probesize", "1", 0);
    if (flags & DENIED) av_dict_set(&opts, "format_whitelist", "wav,mp3", 0);
    if (flags & SKIP) av_dict_set(&opts, "skip_initial_bytes", "3", 0);
    if (flags & CUSTOM) {
        if (avio_open(&borrowed, path, AVIO_FLAG_READ) < 0) exit(2);
        av_freep(&borrowed->protocol_whitelist);
        borrowed->protocol_whitelist = av_strdup("file");
        av_freep(&borrowed->protocol_blacklist);
        borrowed->protocol_blacklist = av_strdup("ftp");
        s->pb = borrowed;
    }
    if (flags & FAIL_ALLOC)
        av_max_alloc(1);
    int ret = avformat_open_input(&s, path, &fmt.p, &opts);
    av_max_alloc(INT_MAX);
    printf("open=%d null=%d\n", ret, !s);
    dictionary("returned options", opts);
    if (s) {
        open_result(s);
        if (flags & ID3)
            packet_history(s, 3);
    }
    avformat_close_input(&s);
    avformat_close_input(&s);
    printf("closed null=%d io_closes=%d\n", !s, state.io_closes);
    if (borrowed && !state.io_closes) {
        int64_t pos = avio_tell(borrowed);
        printf("borrowed still readable pos=%"PRId64" next=%u\n", pos, avio_r8(borrowed));
        avio_closep(&borrowed);
    }
    av_dict_free(&opts);
}

static void manual_close(const char *name, const char *path, int image, int custom)
{
    printf("case %s\n", name);
    State state = { .flags = NOFILE };
    AVFormatContext *s = context(&state);
    FFInputFormat fmt = input(&state);
    AVIOContext *io;
    if (avio_open(&io, path, AVIO_FLAG_READ) < 0) exit(2);
    if (image) fmt.p.name = "image2";
    if (custom) s->flags |= AVFMT_FLAG_CUSTOM_IO;
    s->iformat = &fmt.p;
    s->pb = io;
    avformat_close_input(&s);
    printf("closed null=%d io_closes=%d\n", !s, state.io_closes);
    if (!state.io_closes)
        avio_close(io);
}

static int refused_read(void *opaque, uint8_t *buf, int n)
{
    printf("refused read size=%d\n", n);
    return AVERROR(EIO);
}

static void early_failures(void)
{
    puts("case bad class");
    AVFormatContext *s = avformat_alloc_context();
    AVFormatContext *original = s;
    const AVClass *class = s->av_class;
    s->av_class = NULL;
    int ret = avformat_open_input(&s, NULL, NULL, NULL);
    printf("bad-class ret=%d retained=%d\n", ret, s == original);
    original->av_class = class;
    avformat_free_context(original);

    puts("case no context memory");
    s = NULL;
    av_max_alloc(1);
    ret = avformat_open_input(&s, NULL, NULL, NULL);
    av_max_alloc(INT_MAX);
    printf("allocation ret=%d null=%d\n", ret, !s);

    puts("case custom read error");
    s = avformat_alloc_context();
    AVIOContext *io = avio_alloc_context(av_malloc(64), 64, 0, NULL, refused_read, NULL, NULL);
    s->pb = io;
    ret = avformat_open_input(&s, NULL, NULL, NULL);
    printf("buffer-probe ret=%d null=%d error=%d\n", ret, !s, io->error);
    av_freep(&io->buffer);
    avio_context_free(&io);
    avformat_close_input(NULL);
}

static void probe_packets(const char *label, const char *path, State state, int allocation_fault)
{
    printf("case %s\n", label);
    FFInputFormat fmt = input(&state);
    AVFormatContext *s = context(&state);
    switch (state.media) {
    case AVMEDIA_TYPE_AUDIO: s->audio_codec_id = state.forced; break;
    case AVMEDIA_TYPE_VIDEO: s->video_codec_id = state.forced; break;
    case AVMEDIA_TYPE_DATA: s->data_codec_id = state.forced; break;
    case AVMEDIA_TYPE_SUBTITLE: s->subtitle_codec_id = state.forced; break;
    default: break;
    }
    if (avformat_open_input(&s, path, &fmt.p, NULL) < 0) exit(2);
    FILE *src = fopen(path, "rb");
    if (!src) exit(2);
    static const int sizes[] = { 17, 33, 110, 267, 443 };
    AVPacket *pkt = av_packet_alloc();
    for (unsigned i = 0; i < sizeof(sizes) / sizeof(*sizes); i++) {
        if (av_new_packet(pkt, sizes[i]) < 0) exit(2);
        pkt->size = fread(pkt->data, 1, pkt->size, src);
        if (!pkt->size) {
            av_packet_unref(pkt);
            break;
        }
        pkt->stream_index = 0;
        pkt->dts = pkt->pts = i * 10;
        if (allocation_fault && i == 2) av_max_alloc(128);
        int ret = ff_buffer_packet(s, pkt);
        av_max_alloc(INT_MAX);
        printf("buffer %u ret=%d consumed=%d queued=%"PRId64"\n", i, ret,
               !pkt->buf, (int64_t)ff_fc_internal(s)->raw_packet_buffer_size);
        stream(s->streams[0]);
        av_packet_unref(pkt);
    }
    fclose(src);
    for (;;) {
        int ret = ff_read_packet(s, pkt);
        printf("take %d size=%d pts=%"PRId64" queued=%"PRId64"\n",
               ret, pkt->size, pkt->pts, (int64_t)ff_fc_internal(s)->raw_packet_buffer_size);
        av_packet_unref(pkt);
        if (ret < 0) break;
    }
    stream(s->streams[0]);
    av_packet_free(&pkt);
    avformat_close_input(&s);
}

int main(int argc, char **argv)
{
    setvbuf(stdout, NULL, _IOLBF, 0);
    av_log_set_callback(probe_log);
    if (argc == 3 && !strcmp(argv[1], "media")) {
        puts("case media");
        AVFormatContext *s = NULL;
        int ret = avformat_open_input(&s, argv[2], NULL, NULL);
        printf("open=%d null=%d\n", ret, !s);
        if (!s) return 0;
        open_result(s);
        int info = avformat_find_stream_info(s, NULL);
        printf("find_stream_info=%d\n", info);
        open_result(s);
        packet_history(s, 4);
        avformat_close_input(&s);
        printf("closed null=%d\n", !s);
        return 0;
    }
    if (argc != 4) return 2;
    const char *tagged = argv[1], *audio = argv[2], *video = argv[3];
    early_failures();
    lifecycle("owned IO", tagged, SKIP | CLEAR_PB);
    lifecycle("custom IO", tagged, CUSTOM | SKIP);
    lifecycle("no-file", tagged, NOFILE);
    lifecycle("no-file custom IO", tagged, NOFILE | CUSTOM);
    lifecycle("header missing", tagged, NO_HEADER);
    lifecycle("opening IO failed", tagged, FAIL_IO);
    lifecycle("private option out of range", tagged, BAD_PRIVATE);
    lifecycle("global option out of range", tagged, CUSTOM | BAD_GLOBAL);
    lifecycle("format rejected", tagged, DENIED);
    lifecycle("image number missing", tagged, NEEDNUMBER);
    lifecycle("private cleanup requested", tagged, FAIL_HEADER | CLEANUP);
    lifecycle("header failed", tagged, FAIL_HEADER);
    lifecycle("context option allocation", tagged, CUSTOM | FAIL_ALLOC);
    lifecycle("ID3 picture chapter private", tagged, ID3);
    lifecycle("format metadata priority", tagged, ID3 | METADATA);
    lifecycle("ID3 picture allocation", tagged, ID3 | FAIL_AFTER_HEADER);
    lifecycle("picture queue allocation", tagged, ATTACH_PACKET | FAIL_AFTER_HEADER);
    lifecycle("replace an open decoder", tagged, OPEN_DECODER);
    lifecycle("open ignores final codec refresh error", tagged, OPEN_DECODER | FAIL_AFTER_HEADER);
    manual_close("no-file preserves handle", tagged, 0, 0);
    manual_close("image2 closes handle", tagged, 1, 0);
    manual_close("custom image2 preserves handle", tagged, 1, 1);
    State state = { .flags = NOFILE, .media = AVMEDIA_TYPE_UNKNOWN, .request = 1, .packets = 50 };
    probe_packets("AAC packet probe", audio, state, 0);
    state.request = 99;
    probe_packets("minimum score", audio, state, 0);
    state.initial = AV_CODEC_ID_AAC;
    probe_packets("minimum score same codec", audio, state, 0);
    state = (State){ .flags = NOFILE, .media = AVMEDIA_TYPE_AUDIO, .request = 1,
                     .packets = 2, .rate = 48000, .forced = AV_CODEC_ID_FLAC };
    probe_packets("audio codec override", audio, state, 0);
    state = (State){ .flags = NOFILE, .media = AVMEDIA_TYPE_UNKNOWN, .request = 1, .packets = 20 };
    probe_packets("video format probe", video, state, 0);
    state.rate = 22050;
    probe_packets("video probe with sample rate", video, state, 0);
    state.rate = 0;
    probe_packets("probe allocation failure", video, state, 1);
    return 0;
}
