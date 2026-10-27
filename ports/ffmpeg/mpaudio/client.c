/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _POSIX_C_SOURCE 200809L
#include "client.h"

#include <errno.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>
#include <libavcodec/avcodec.h>
#include <libavformat/avformat.h>
#include <libavutil/avconfig.h>
#include <libavutil/intreadwrite.h>
#include <libswresample/swresample.h>

struct MpaClient {
    int fd, index, terminal;
    enum AVSampleFormat output;
    AVIOContext *io;
    AVFormatContext *demux;
    AVCodecContext *decoder;
    AVPacket *packet;
    AVFrame *decoded, *packed;
    SwrContext *pack;
    void (*on_packet)(void *, const struct MpaPacket *);
    void *observer;
};

static int read_input(void *opaque, uint8_t *data, int size)
{
    struct MpaClient *c = opaque;
    ssize_t n;
    do n = read(c->fd, data, size); while (n < 0 && errno == EINTR);
    return n > 0 ? (int)n : n == 0 ? AVERROR_EOF : AVERROR(errno);
}

static int64_t seek_input(void *opaque, int64_t offset, int whence)
{
    struct MpaClient *c = opaque;
    if (whence == AVSEEK_SIZE) {
        struct stat st;
        return fstat(c->fd, &st) < 0 ? AVERROR(errno) : st.st_size;
    }
    off_t pos = lseek(c->fd, offset, whence);
    return pos < 0 ? AVERROR(errno) : pos;
}

int mpa_client_open(struct MpaClient **out, FILE *input, bool seekable,
                    enum MpaDecoder decoder, enum MpaOutput output)
{
    const AVCodec *codec;
    switch (decoder) {
    case MPA_DEFAULT: codec = avcodec_find_decoder(AV_CODEC_ID_MP3); break;
    case MPA_FIXED:   codec = avcodec_find_decoder_by_name("mp3"); break;
    case MPA_FLOAT:   codec = avcodec_find_decoder_by_name("mp3float"); break;
    default: return AVERROR(EINVAL);
    }
    if (!codec) return AVERROR_DECODER_NOT_FOUND;
    if (output != MPA_S16LE && output != MPA_F32LE) return AVERROR(EINVAL);
    const AVInputFormat *mp3 = av_find_input_format("mp3");
    if (!mp3) return AVERROR_DEMUXER_NOT_FOUND;

    struct MpaClient *c = av_mallocz(sizeof(*c));
    if (!c) return AVERROR(ENOMEM);
    int ret = AVERROR(ENOMEM);
    c->fd = fileno(input);
    struct stat st;
    if (fstat(c->fd, &st) < 0) {
        ret = AVERROR(errno);
        goto fail;
    }
    c->output = output == MPA_S16LE ? AV_SAMPLE_FMT_S16 : AV_SAMPLE_FMT_FLT;
    c->demux = avformat_alloc_context();
    c->decoder = avcodec_alloc_context3(codec);
    c->packet = av_packet_alloc();
    c->decoded = av_frame_alloc();
    c->packed = av_frame_alloc();
    c->pack = swr_alloc();
    if (!c->demux || !c->decoder || !c->packet || !c->decoded || !c->packed || !c->pack) goto fail;
    uint8_t *buffer = av_malloc(32768);
    if (!buffer) goto fail;
    c->io = avio_alloc_context(buffer, 32768, 0, c, read_input, NULL,
                               seekable && S_ISREG(st.st_mode) ? seek_input : NULL);
    if (!c->io) {
        av_free(buffer);
        goto fail;
    }
    c->demux->pb = c->io;
    ret = avformat_open_input(&c->demux, NULL, mp3, NULL);
    if (ret < 0) goto fail;
    ret = avformat_find_stream_info(c->demux, NULL);
    if (ret < 0) goto fail;
    ret = av_find_best_stream(c->demux, AVMEDIA_TYPE_AUDIO, -1, -1, NULL, 0);
    if (ret < 0) goto fail;
    c->index = ret;
    AVStream *stream = c->demux->streams[c->index];
    if (stream->codecpar->codec_id != AV_CODEC_ID_MP3 || !stream->codecpar->sample_rate) {
        ret = AVERROR_INVALIDDATA;
        goto fail;
    }
    ret = avcodec_parameters_to_context(c->decoder, stream->codecpar);
    if (ret < 0) goto fail;
    c->decoder->pkt_timebase = stream->time_base;
    ret = avcodec_open2(c->decoder, codec, NULL);
    if (ret < 0) goto fail;
    *out = c;
    return 0;
fail:
    mpa_client_close(&c);
    return ret;
}

const char *mpa_client_route(const struct MpaClient *c)
{
    /* These two pinned builds register the same public codec names. The
       configure string comes from the linked AVCodec library itself. */
    (void)c;
    return strstr(avcodec_configuration(), "--enable-libvive-mpaudio")
         ? "registered-hybrid" : "stock-libavcodec";
}

const char *mpa_client_decoder(const struct MpaClient *c)
{
    return c->decoder->codec->name;
}

struct MpaTimeline mpa_client_timeline(const struct MpaClient *c)
{
    const AVStream *s = c->demux->streams[c->index];
    return (struct MpaTimeline){s->time_base.num, s->time_base.den, s->start_time, s->duration};
}

void mpa_client_observe(struct MpaClient *c, void (*on_packet)(void *, const struct MpaPacket *),
                        void *opaque)
{
    c->on_packet = on_packet;
    c->observer = opaque;
}

static int feed(struct MpaClient *c)
{
    AVPacket *p = c->packet;
    int ret;
    while ((ret = av_read_frame(c->demux, p)) >= 0) {
        if (p->stream_index != c->index) {
            av_packet_unref(p);
            continue;
        }
        if (c->on_packet) {
            const uint8_t *s = av_packet_get_side_data(p, AV_PKT_DATA_SKIP_SAMPLES, NULL);
            struct MpaPacket packet = {p->pos, p->pts, p->dts, p->duration, p->size,
                                       s ? AV_RL32(s) : 0, s ? AV_RL32(s + 4) : 0};
            c->on_packet(c->observer, &packet);
        }
        ret = avcodec_send_packet(c->decoder, p);
        av_packet_unref(p);
        return ret;
    }
    return ret == AVERROR_EOF ? avcodec_send_packet(c->decoder, NULL) : ret;
}

static int publish(struct MpaClient *c, struct MpaFrame *out)
{
    AVFrame *f = c->decoded, *p = c->packed;
    av_frame_unref(p);
    p->format = c->output;
    p->sample_rate = f->sample_rate;
    int ret = av_channel_layout_copy(&p->ch_layout, &f->ch_layout);
    if (ret < 0) return ret;
    ret = swr_convert_frame(c->pack, p, f);
    if (ret == AVERROR_INPUT_CHANGED || ret == AVERROR_OUTPUT_CHANGED ||
        ret == (AVERROR_INPUT_CHANGED | AVERROR_OUTPUT_CHANGED)) {
        swr_close(c->pack);
        ret = swr_convert_frame(c->pack, p, f);
    }
    if (ret < 0) return ret;
    int width = av_get_bytes_per_sample(c->output);
    size_t bytes = (size_t)p->nb_samples * p->ch_layout.nb_channels * width;
#if AV_HAVE_BIGENDIAN
    for (size_t i = 0; i < bytes; i += width) {
        if (width == 2) AV_WL16(p->data[0] + i, AV_RN16(p->data[0] + i));
        else AV_WL32(p->data[0] + i, AV_RN32(p->data[0] + i));
    }
#endif
    *out = (struct MpaFrame){p->data[0], bytes, p->nb_samples, p->ch_layout.nb_channels,
                             p->sample_rate, f->pts, f->pkt_dts, f->duration, p->buf[0]};
    p->buf[0] = NULL;  /* Transfer the packed plane independently of both AVFrames. */
    return 1;
}

int mpa_client_next(struct MpaClient *c, struct MpaFrame *out)
{
    int ret = c->terminal;
    while (!ret) {
        ret = avcodec_receive_frame(c->decoder, c->decoded);
        if (ret >= 0) {
            ret = publish(c, out);
            av_frame_unref(c->decoded);
            if (ret > 0) return ret;
        } else if (ret == AVERROR(EAGAIN)) {
            ret = feed(c);
        }
    }
    c->terminal = ret;
    return ret == AVERROR_EOF ? 0 : ret;
}

void mpa_client_frame_release(struct MpaFrame *frame)
{
    av_buffer_unref(&frame->owner);
    *frame = (struct MpaFrame){0};
}

int mpa_client_frame_write(struct MpaFrame *frame, FILE *output)
{
    int ret = 0;
    if (fwrite(frame->data, 1, frame->bytes, output) != frame->bytes || fflush(output))
        ret = AVERROR(errno ? errno : EIO);
    mpa_client_frame_release(frame);
    return ret;
}

int mpa_client_write(struct MpaClient *c, FILE *output)
{
    struct MpaFrame frame;
    int ret;
    while ((ret = mpa_client_next(c, &frame)) > 0) {
        ret = mpa_client_frame_write(&frame, output);
        if (ret < 0) break;
    }
    return ret;
}

void mpa_client_close(struct MpaClient **client)
{
    struct MpaClient *c = *client;
    if (!c) return;
    swr_free(&c->pack);
    av_frame_free(&c->packed);
    av_frame_free(&c->decoded);
    av_packet_free(&c->packet);
    avcodec_free_context(&c->decoder);
    avformat_close_input(&c->demux);
    if (c->io) av_freep(&c->io->buffer);
    avio_context_free(&c->io);
    av_freep(client);
}
