/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavformat/avformat.h"
#include "libavutil/hwcontext.h"
#include "libavutil/imgutils.h"

/* A returned frame counts only after it was received in the selected hardware
 * format and transferred from that device. The driver chooses its native
 * downloadable pixel format, including after any midstream layout change. */
typedef struct Stream {
    enum AVPixelFormat hw_format;
    int stream_no, offered, pictures;
    int64_t bytes;
    const char *stage;
} Stream;

static enum AVPixelFormat choose_format(AVCodecContext *ctx, const enum AVPixelFormat *formats)
{
    Stream *s = ctx->opaque;
    for (; *formats != AV_PIX_FMT_NONE; formats++) {
        if (*formats == s->hw_format) { s->offered++; return *formats; }
    }
    return AV_PIX_FMT_NONE;
}

static int download(Stream *s, AVFrame *given, AVFrame *sw)
{
    if (given->format != s->hw_format || !given->hw_frames_ctx) return AVERROR_INVALIDDATA;
    enum AVPixelFormat *formats = NULL;
    const AVHWFramesContext *pool = (const AVHWFramesContext *)given->hw_frames_ctx->data;
    int ret = av_hwframe_transfer_get_formats(given->hw_frames_ctx, AV_HWFRAME_TRANSFER_DIRECTION_FROM, &formats, 0);
    if (ret < 0) return ret;
    sw->format = formats[0];
    for (const enum AVPixelFormat *f = formats; *f != AV_PIX_FMT_NONE; f++)
        if (*f == pool->sw_format) sw->format = *f;
    av_free(formats);
    ret = av_hwframe_transfer_data(sw, given, 0);
    if (ret < 0) return ret;
    int size = av_image_get_buffer_size(sw->format, sw->width, sw->height, 1);
    if (size < 0) return size;
    uint8_t *raw = av_malloc(size);
    if (!raw) return AVERROR(ENOMEM);
    ret = av_image_copy_to_buffer(raw, size, (const uint8_t *const *)sw->data, sw->linesize,
                                  sw->format, sw->width, sw->height, 1);
    if (ret >= 0) {
        const uint32_t frame[] = { s->stream_no, sw->format, sw->width, sw->height, size };
        if (fwrite(frame, sizeof(frame), 1, stdout) != 1 || fwrite(raw, 1, size, stdout) != (size_t)size) ret = AVERROR(EIO);
        else { s->pictures++; s->bytes += size; }
    }
    av_free(raw);
    av_frame_unref(sw);
    return ret;
}

static int receive(Stream *s, AVCodecContext *ctx, AVFrame *hw, AVFrame *sw)
{
    int ret;
    for (;;) {
        s->stage = "receive";
        ret = avcodec_receive_frame(ctx, hw);
        if (ret == AVERROR(EAGAIN) || ret == AVERROR_EOF) return 0;
        if (ret < 0) return ret;
        s->stage = "transfer";
        ret = download(s, hw, sw);
        av_frame_unref(hw);
        if (ret < 0) return ret;
    }
}

static int decode(const char *path, const AVCodec *codec, AVBufferRef *device, Stream *s)
{
    AVFormatContext *file = NULL;
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVFrame *hw = av_frame_alloc(), *sw = av_frame_alloc();
    AVPacket *pkt = av_packet_alloc();
    int ret = AVERROR(ENOMEM);
    if (!ctx || !hw || !sw || !pkt) goto done;
    s->stage = "input";
    if ((ret = avformat_open_input(&file, path, NULL, NULL)) < 0) goto done;
    if ((ret = avformat_find_stream_info(file, NULL)) < 0) goto done;
    int index = av_find_best_stream(file, AVMEDIA_TYPE_VIDEO, -1, -1, NULL, 0);
    if (index < 0) { ret = index; goto done; }
    if ((ret = avcodec_parameters_to_context(ctx, file->streams[index]->codecpar)) < 0) goto done;
    ctx->opaque = s;
    ctx->get_format = choose_format;
    ctx->hw_device_ctx = av_buffer_ref(device);
    ctx->thread_count = 1;
    if (!ctx->hw_device_ctx) { ret = AVERROR(ENOMEM); goto done; }
    s->stage = "open";
    if ((ret = avcodec_open2(ctx, codec, NULL)) < 0) goto done;
    while ((ret = av_read_frame(file, pkt)) >= 0) {
        if (pkt->stream_index == index) {
            s->stage = "submit";
            if ((ret = avcodec_send_packet(ctx, pkt)) < 0) goto done;
            if ((ret = receive(s, ctx, hw, sw)) < 0) goto done;
        }
        av_packet_unref(pkt);
    }
    if (ret != AVERROR_EOF) { s->stage = "demux"; goto done; }
    s->stage = "flush";
    if ((ret = avcodec_send_packet(ctx, NULL)) >= 0) ret = receive(s, ctx, hw, sw);
    if (ret >= 0) s->stage = "done";
done:
    av_packet_free(&pkt); av_frame_free(&hw); av_frame_free(&sw);
    avcodec_free_context(&ctx); avformat_close_input(&file);
    return ret;
}

int main(int argc, char **argv)
{
    if (argc < 5) return 2;
    const AVCodec *codec = avcodec_find_decoder_by_name(argv[3]);
    enum AVHWDeviceType type = av_hwdevice_find_type_by_name(argv[1]);
    enum AVPixelFormat fmt = AV_PIX_FMT_NONE;
    if (!codec) return 2;
    for (int i = 0;; i++) {
        const AVCodecHWConfig *config = avcodec_get_hw_config(codec, i);
        if (!config) break;
        if (config->device_type == type && (config->methods & AV_CODEC_HW_CONFIG_METHOD_HW_DEVICE_CTX)) {
            fmt = config->pix_fmt; break;
        }
    }
    if (fmt == AV_PIX_FMT_NONE) { fprintf(stderr, "VP9 has no %s device configuration\n", argv[1]); return 3; }
    AVBufferRef *device = NULL;
    int ret = av_hwdevice_ctx_create(&device, type, strcmp(argv[2], "-") ? argv[2] : NULL, NULL, 0);
    if (ret < 0) { fprintf(stderr, "device initialization: %s\n", av_err2str(ret)); return 4; }
    for (int i = 4; i < argc; i++) {
        Stream s = { .hw_format = fmt, .stream_no = i - 4, .stage = "allocation" };
        ret = decode(argv[i], codec, device, &s);
        fprintf(stderr, "vp9-hardware %d %s %d %d %d %"PRId64"\n", i - 4, s.stage, ret, s.offered, s.pictures, s.bytes);
    }
    av_buffer_unref(&device);
    return fflush(stdout) == 0 ? 0 : 5;
}
