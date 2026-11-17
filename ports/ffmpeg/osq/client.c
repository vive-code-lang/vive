/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <errno.h>
#include <inttypes.h>
#include <limits.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <libavcodec/avcodec.h>
#include <libavformat/avformat.h>
#include <libavutil/intreadwrite.h>
#include <libavutil/mem.h>

typedef struct Input {
    uint8_t *data;
    int size, pos, chunk;
} Input;

static Input load(const char *path)
{
    FILE *file = fopen(path, "rb");
    assert(file && !fseek(file, 0, SEEK_END));
    long n = ftell(file);
    assert(n >= 0 && n <= INT_MAX && !fseek(file, 0, SEEK_SET));
    Input in = { .data = av_mallocz(n + AV_INPUT_BUFFER_PADDING_SIZE), .size = (int)n };
    assert(in.data && fread(in.data, 1, n, file) == (size_t)n);
    fclose(file);
    return in;
}

static void message(void *ctx, int level, const char *format, va_list args)
{
    if (level <= AV_LOG_WARNING)
        vfprintf(stderr, format, args);
}

static int read_bytes(void *opaque, uint8_t *dst, int size)
{
    Input *in = opaque;
    int n = FFMIN(size, FFMIN(in->chunk, in->size - in->pos));
    if (!n) return AVERROR_EOF;
    memcpy(dst, in->data + in->pos, n);
    in->pos += n;
    return n;
}

static int64_t seek_bytes(void *opaque, int64_t off, int whence)
{
    Input *in = opaque;
    if (whence == AVSEEK_SIZE) return in->size;
    if (whence == SEEK_CUR) off += in->pos;
    if (whence == SEEK_END) off += in->size;
    if (off < 0 || off > in->size) return AVERROR(EINVAL);
    return in->pos = (int)off;
}

static void demux(const char *src, const char *out, int chunk, int seekable)
{
    Input input = load(src);
    input.chunk = chunk;
    AVProbeData pd = { .filename = "", .buf = input.data, .buf_size = input.size };
    int score;
    const AVInputFormat *found = av_probe_input_format3(&pd, 1, &score);
    printf("probe %s %d\n", found ? found->name : "-", score);
    AVIOContext *io = avio_alloc_context(av_malloc(256), 256, 0, &input, read_bytes,
                                          NULL, seekable ? seek_bytes : NULL);
    AVFormatContext *fmt = avformat_alloc_context();
    AVPacket *packet = av_packet_alloc();
    FILE *payload = fopen(out, "wb");
    assert(io && fmt && packet && payload);
    fmt->pb = io;
    fmt->flags |= AVFMT_FLAG_CUSTOM_IO;
    int rc = avformat_open_input(&fmt, NULL, av_find_input_format("osq"), NULL);
    printf("open %d\n", rc);
    if (rc >= 0) {
        const AVStream *s = fmt->streams[0];
        const AVCodecParameters *p = s->codecpar;
        printf("stream %s %d %d %" PRId64 " %" PRId64 " %d/%d ",
               avcodec_get_name(p->codec_id), p->sample_rate, p->ch_layout.nb_channels,
               s->start_time, s->duration, s->time_base.num, s->time_base.den);
        for (int i = 0; i < p->extradata_size; ++i) printf("%02x", p->extradata[i]);
        putchar('\n');
        while ((rc = av_read_frame(fmt, packet)) >= 0) {
            printf("packet %d %d %" PRId64 " %" PRId64 " %" PRId64 " %" PRId64 " %d\n",
                   packet->stream_index, packet->size, packet->pts, packet->dts,
                   packet->duration, packet->pos, packet->flags);
            assert(fwrite(packet->data, 1, packet->size, payload) == (size_t)packet->size);
            av_packet_unref(packet);
        }
        printf("end %d\n", rc);
    }
    fclose(payload);
    av_packet_free(&packet);
    avformat_close_input(&fmt);
    av_freep(&io->buffer);
    avio_context_free(&io);
    av_free(input.data);
}

static int deny_buffer(AVCodecContext *ctx, AVFrame *frame, int flags)
{
    puts("allocation refused");
    return AVERROR(ENOMEM);
}

typedef struct Decoder {
    AVCodecContext *ctx;
    AVFrame *frame;
    AVPacket *packet;
    FILE *out;
    int frames;
} Decoder;

static void output(Decoder *d)
{
    const AVFrame *f = d->frame;
    int width = av_get_bytes_per_sample(f->format);
    assert(av_sample_fmt_is_planar(f->format));
    printf("frame %d %d %d %s %" PRId64 " %" PRId64 "\n", f->nb_samples, f->sample_rate,
           f->ch_layout.nb_channels, av_get_sample_fmt_name(f->format), f->pts, f->duration);
    for (int i = 0; i < f->nb_samples; ++i) {
        for (int ch = 0; ch < f->ch_layout.nb_channels; ++ch) {
            const uint8_t *p = f->extended_data[ch] + i * width;
            uint32_t value = width == 1 ? p[0] : width == 2 ? AV_RN16(p) : AV_RN32(p);
            for (int b = 0; b < width; ++b) fputc(value >> (8*b) & 255, d->out);
        }
    }
    ++d->frames;
    av_frame_unref(d->frame);
}

static int feed(Decoder *d, Input raw, int chunk, int stop_after_frame)
{
    static const int mixed[] = {1, 17, 601, 3, 4096, 29};
    int pos = 0, part = 0, emitted = d->frames;
    while (pos < raw.size) {
        int n = FFMIN(chunk ? chunk : mixed[part % 6], raw.size - pos);
        assert(!av_new_packet(d->packet, n));
        memcpy(d->packet->data, raw.data + pos, n);
        d->packet->pts = d->packet->dts = 800 + pos;
        d->packet->duration = n;
        int rc = avcodec_send_packet(d->ctx, d->packet);
        printf("send %d %d %d\n", pos, n, rc);
        av_packet_unref(d->packet);
        if (rc < 0) return rc;
        pos += n;
        ++part;
        while ((rc = avcodec_receive_frame(d->ctx, d->frame)) >= 0) {
            output(d);
            if (stop_after_frame && d->frames != emitted) return 0;
        }
        printf("receive %d\n", rc);
        if (rc != AVERROR(EAGAIN)) return rc;
    }
    return 0;
}

static void drain(Decoder *d)
{
    int rc = avcodec_send_packet(d->ctx, NULL);
    printf("drain %d\n", rc);
    while (rc >= 0 && (rc = avcodec_receive_frame(d->ctx, d->frame)) >= 0) output(d);
    printf("drained %d\n", rc);
}

static void decode(const char *extra, const char *src, const char *out, int chunk, const char *mode)
{
    Input info = load(extra), raw = load(src);
    const AVCodec *codec = avcodec_find_decoder(AV_CODEC_ID_OSQ);
    Decoder d = { avcodec_alloc_context3(codec), av_frame_alloc(), av_packet_alloc(), fopen(out, "wb"), 0 };
    assert(codec && d.ctx && d.frame && d.packet && d.out);
    d.ctx->extradata = info.data;
    d.ctx->extradata_size = info.size;
    d.ctx->thread_count = 1;
    d.ctx->pkt_timebase = (AVRational){1,48000};
    const char *limit = getenv("OSQ_TEST_MAX_ALLOC");
    if (limit) av_max_alloc(strtoull(limit, NULL, 10));
    if (!strcmp(mode, "deny")) d.ctx->get_buffer2 = deny_buffer;
    int rc = avcodec_open2(d.ctx, codec, NULL);
    printf("open %d\n", rc);
    if (rc >= 0) {
        if (!strcmp(mode, "partial") || !strcmp(mode, "mid")) {
            Input prefix = raw;
            if (!strcmp(mode, "partial")) prefix.size = FFMIN(raw.size, 5);
            feed(&d, prefix, chunk, !strcmp(mode, "mid"));
            avcodec_flush_buffers(d.ctx);
            puts("flush");
        }
        if (feed(&d, raw, chunk, 0) >= 0) drain(&d);
        if (!strcmp(mode, "post-drain")) {
            avcodec_flush_buffers(d.ctx);
            puts("flush");
            if (feed(&d, raw, chunk, 0) >= 0) drain(&d);
        }
    }
    fclose(d.out);
    avcodec_free_context(&d.ctx);
    av_frame_free(&d.frame);
    av_packet_free(&d.packet);
    av_free(raw.data);
}

int main(int argc, char **argv)
{
    av_log_set_callback(message);
    if (argc == 6 && !strcmp(argv[1], "demux")) {
        demux(argv[2], argv[3], atoi(argv[4]), atoi(argv[5]));
    } else {
        assert(argc == 7 && !strcmp(argv[1], "decode"));
        decode(argv[2], argv[3], argv[4], atoi(argv[5]), argv[6]);
    }
    return 0;
}
