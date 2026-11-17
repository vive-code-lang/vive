/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavformat/avformat.h"
#include "libavutil/opt.h"

/* Hold the first returned packet or frame through subsequent calls and close.
 * A client that takes a buffer reference must still see its original bytes. */
typedef struct Retained {
    AVBufferRef *owner;
    const uint8_t *data;
    uint8_t *original;
    size_t size;
} Retained;

static void retain(Retained *r, const AVBufferRef *owner, const uint8_t *data, size_t size)
{
    if (r->owner)
        return;
    r->owner = av_buffer_ref(owner);
    r->data = data;
    r->original = av_memdup(data, size);
    r->size = size;
    if (!r->owner || !r->original)
        exit(2);
}

static void release(Retained *r)
{
    if (r->owner) {
        if (memcmp(r->data, r->original, r->size)) {
            fputs("retained output changed after codec close\n", stderr);
            exit(2);
        }
        printf("retained %zu\n", r->size);
    }
    av_free(r->original);
    av_buffer_unref(&r->owner);
}

static void packet_info(const AVPacket *p)
{
    printf("packet %d %" PRId64 " %" PRId64 " %" PRId64 " %d %" PRId64 "\n",
           p->size, p->pts, p->dts, p->duration, p->flags, p->pos);
}

static void write_bytes(FILE *out, const uint8_t *data, size_t size)
{
    if (size && fwrite(data, 1, size, out) != size)
        exit(2);
}

static int receive_frames(AVCodecContext *codec, AVFrame *frame, Retained *held, FILE *out)
{
    int ret;
    while ((ret = avcodec_receive_frame(codec, frame)) >= 0) {
        const size_t size = (size_t)frame->nb_samples * frame->ch_layout.nb_channels *
                            av_get_bytes_per_sample(frame->format);
        printf("frame %d %d %d %d %" PRId64 " %" PRId64 "\n", frame->nb_samples,
               frame->format, frame->ch_layout.nb_channels, frame->sample_rate,
               frame->pts, frame->duration);
        retain(held, av_frame_get_plane_buffer(frame, 0), frame->data[0], size);
        write_bytes(out, frame->data[0], size);
        av_frame_unref(frame);
    }
    printf("receive %d\n", ret);
    return ret;
}

static void decode(const char *path, const char *password, int strict, int seek, FILE *out)
{
    AVFormatContext *fmt = avformat_alloc_context();
    AVCodecContext *codec = NULL;
    AVPacket *packet = av_packet_alloc();
    AVFrame *frame = av_frame_alloc();
    Retained held = { 0 };
    int ret;
    if (!fmt || !packet || !frame)
        exit(2);
    if (strict)
        fmt->error_recognition = AV_EF_CRCCHECK | AV_EF_EXPLODE;
    ret = avformat_open_input(&fmt, path, av_find_input_format("tta"), NULL);
    printf("demux %d\n", ret);
    if (ret < 0)
        goto done;
    AVStream *stream = fmt->streams[0];
    AVCodecParameters *par = stream->codecpar;
    const AVDictionaryEntry *tag = av_dict_get(fmt->metadata, "title", NULL, 0);
    printf("stream %d %d %d %d %d/%d %" PRId64 " %s\n", par->ch_layout.nb_channels,
           par->sample_rate, par->bits_per_raw_sample, par->extradata_size, stream->time_base.num,
           stream->time_base.den, stream->duration, tag ? tag->value : "(none)");
    const AVCodec *impl = avcodec_find_decoder(AV_CODEC_ID_TTA);
    codec = avcodec_alloc_context3(impl);
    if (!codec || avcodec_parameters_to_context(codec, par) < 0)
        exit(2);
    codec->err_recognition = fmt->error_recognition;
    if (strcmp(password, "-"))
        printf("password %d\n", av_opt_set(codec->priv_data, "password", password, 0));
    ret = avcodec_open2(codec, impl, NULL);
    printf("open %d\n", ret);
    if (ret < 0)
        goto done;
    if (seek) {
        const int64_t ts = stream->duration / 2;
        ret = av_seek_frame(fmt, stream->index, ts, AVSEEK_FLAG_BACKWARD);
        printf("seek %" PRId64 " %d\n", ts, ret);
        if (ret < 0)
            goto done;
        avcodec_flush_buffers(codec);
    }
    while ((ret = av_read_frame(fmt, packet)) >= 0) {
        packet_info(packet);
        ret = avcodec_send_packet(codec, packet);
        printf("send %d\n", ret);
        av_packet_unref(packet);
        if (ret < 0)
            break;
        ret = receive_frames(codec, frame, &held, out);
        if (ret != AVERROR(EAGAIN))
            break;
    }
    printf("read-end %d\n", ret);
    ret = avcodec_send_packet(codec, NULL);
    printf("drain %d\n", ret);
    if (ret >= 0)
        receive_frames(codec, frame, &held, out);
done:
    av_frame_free(&frame);
    av_packet_free(&packet);
    avcodec_free_context(&codec);
    avformat_close_input(&fmt);
    release(&held);
}

static void receive_packets(AVCodecContext *codec, AVPacket *packet, Retained *held, FILE *out)
{
    int ret;
    while ((ret = avcodec_receive_packet(codec, packet)) >= 0) {
        packet_info(packet);
        retain(held, packet->buf, packet->data, packet->size);
        write_bytes(out, packet->data, packet->size);
        av_packet_unref(packet);
    }
    printf("receive %d\n", ret);
}

static void encode(int bits, int channels, int rate, FILE *out)
{
    const AVCodec *impl = avcodec_find_encoder(AV_CODEC_ID_TTA);
    AVCodecContext *codec = avcodec_alloc_context3(impl);
    AVPacket *packet = av_packet_alloc();
    Retained held = { 0 };
    if (!codec || !packet)
        exit(2);
    codec->sample_fmt = bits == 8 ? AV_SAMPLE_FMT_U8 : bits == 16 ? AV_SAMPLE_FMT_S16 : AV_SAMPLE_FMT_S32;
    codec->bits_per_raw_sample = bits;
    codec->sample_rate = rate;
    codec->time_base = (AVRational){ 1, rate };
    av_channel_layout_default(&codec->ch_layout, channels);
    int ret = avcodec_open2(codec, impl, NULL);
    printf("open %d frame-size %d\n", ret, codec->frame_size);
    if (ret < 0)
        goto done;
    int64_t pos = 0;
    for (int k = 0; k < 3; k++) {
        AVFrame *frame = av_frame_alloc();
        if (!frame)
            exit(2);
        frame->format = codec->sample_fmt;
        frame->sample_rate = rate;
        frame->pts = pos + 123;
        frame->nb_samples = k == 2 ? 17 : codec->frame_size;
        if (av_channel_layout_copy(&frame->ch_layout, &codec->ch_layout) < 0 ||
            av_frame_get_buffer(frame, 0) < 0)
            exit(2);
        for (int i = 0; i < frame->nb_samples; i++) {
            for (int ch = 0; ch < channels; ch++) {
                const int lane = i * channels + ch;
                const uint32_t v = 0x9e3779b1u * (unsigned)(pos + i + 31 * ch);
                if (bits == 8)
                    frame->data[0][lane] = v >> 24;
                else if (bits == 16)
                    ((uint16_t *)frame->data[0])[lane] = v >> 16;
                else
                    ((uint32_t *)frame->data[0])[lane] = v & 0xffffff00u;
            }
        }
        pos += frame->nb_samples;
        ret = avcodec_send_frame(codec, frame);
        printf("send %d\n", ret);
        av_frame_free(&frame);
        if (ret < 0)
            break;
        receive_packets(codec, packet, &held, out);
    }
    ret = avcodec_send_frame(codec, NULL);
    printf("drain %d\n", ret);
    if (ret >= 0)
        receive_packets(codec, packet, &held, out);
done:
    av_packet_free(&packet);
    avcodec_free_context(&codec);
    release(&held);
}

/* A native TTA file queues packet payloads until it can write the seek table. */
static void queue(const char *path, const char *history, FILE *out)
{
    AVFormatContext *src = NULL, *dst = NULL;
    AVPacket *packet = av_packet_alloc();
    if (!packet || avformat_open_input(&src, path, av_find_input_format("tta"), NULL) < 0 ||
        avformat_alloc_output_context2(&dst, NULL, "tta", NULL) < 0)
        exit(2);
    AVStream *stream = avformat_new_stream(dst, NULL);
    if (!stream || avcodec_parameters_copy(stream->codecpar, src->streams[0]->codecpar) < 0)
        exit(2);
    av_dict_set(&dst->metadata, "title", "queue test", 0);
    if (avio_open_dyn_buf(&dst->pb) < 0)
        exit(2);
    int ret = avformat_write_header(dst, NULL);
    printf("header %d size %" PRId64 "\n", ret, avio_tell(dst->pb));
    if (ret < 0)
        exit(2);
    const int size = stream->codecpar->sample_rate * 256 / 245;
    int64_t pos = 0;
    for (int i = 0; i < 3 && strcmp(history, "empty"); i++) {
        if (av_read_frame(src, packet) < 0)
            exit(2);
        packet->stream_index = stream->index;
        packet->duration = i == 2 || (i == 1 && !strcmp(history, "two-short")) ? size / 2 + i : size;
        packet->pts = packet->dts = pos;
        pos += packet->duration;
        ret = av_write_frame(dst, packet);
        printf("write %d result %d size %" PRId64 "\n", i, ret, avio_tell(dst->pb));
        av_packet_unref(packet);
        if (ret < 0)
            break;
    }
    ret = av_write_trailer(dst);
    printf("trailer %d size %" PRId64 "\n", ret, avio_tell(dst->pb));
    uint8_t *data;
    const int length = avio_close_dyn_buf(dst->pb, &data);
    if (length < 0)
        exit(2);
    dst->pb = NULL;
    write_bytes(out, data, length);
    av_free(data);
    av_packet_free(&packet);
    avformat_free_context(dst);
    avformat_close_input(&src);
}

int main(int argc, char **argv)
{
    av_log_set_level(AV_LOG_QUIET);
    if (argc < 4)
        return 2;
    FILE *out = fopen(argv[2], "wb");
    if (!out)
        return 2;
    if (!strcmp(argv[1], "decode") && argc == 7)
        decode(argv[3], argv[4], atoi(argv[5]), atoi(argv[6]), out);
    else if (!strcmp(argv[1], "encode") && argc == 6)
        encode(atoi(argv[3]), atoi(argv[4]), atoi(argv[5]), out);
    else if (!strcmp(argv[1], "queue") && argc == 5)
        queue(argv[3], argv[4], out);
    else
        return 2;
    return fclose(out) != 0;
}
