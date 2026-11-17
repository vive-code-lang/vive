/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavformat/avformat.h"
#include "libavutil/imgutils.h"
#include "libavutil/md5.h"
#include "libavutil/mem.h"

/* A truncated picture may publish pixels the decoder never wrote. Use a
 * caller-defined initial image so those pixels have a reproducible value. */
static int picture_buffer(AVCodecContext *codec, AVFrame *f, int flags)
{
    int ret = avcodec_default_get_buffer2(codec, f, flags);
    if (ret < 0)
        return ret;
    for (unsigned i = 0; i < AV_NUM_DATA_POINTERS && f->buf[i]; i++)
        memset(f->buf[i]->data, 0xa5, f->buf[i]->size);
    return 0;
}

static int read_frames(AVCodecContext *codec, AVFrame *f)
{
    int ret;
    while ((ret = avcodec_receive_frame(codec, f)) == 0) {
        uint8_t digest[16];
        int size = av_image_get_buffer_size(f->format, f->width, f->height, 1);
        if (size < 0)
            return size;
        uint8_t *data = av_malloc(size);
        if (!data)
            return AVERROR(ENOMEM);
        int copied = av_image_copy_to_buffer(data, size, (const uint8_t *const *)f->data,
                                             f->linesize, f->format, f->width, f->height, 1);
        if (copied < 0) {
            av_free(data);
            return copied;
        }
        av_md5_sum(digest, data, copied);
        av_free(data);
        printf("F %d %d %d %d %" PRId64 " ", f->width, f->height, f->format, f->flags, f->pts);
        for (unsigned i = 0; i < sizeof(digest); i++)
            printf("%02x", digest[i]);
        putchar('\n');
        av_frame_unref(f);
    }
    return ret;
}

int main(int argc, char **argv)
{
    AVFormatContext *format = NULL;
    AVCodecContext *codec = NULL;
    AVPacket *packet = av_packet_alloc();
    AVFrame *frame = av_frame_alloc();
    const AVCodec *decoder;
    int stream, ret = 1;
    if (argc != 2 || !packet || !frame)
        goto done;
    av_log_set_level(AV_LOG_QUIET);
    if (avformat_open_input(&format, "pipe:0", av_find_input_format("hevc"), NULL) < 0 ||
        avformat_find_stream_info(format, NULL) < 0 ||
        (stream = av_find_best_stream(format, AVMEDIA_TYPE_VIDEO, -1, -1, &decoder, 0)) < 0 ||
        !(codec = avcodec_alloc_context3(decoder)) ||
        avcodec_parameters_to_context(codec, format->streams[stream]->codecpar) < 0)
        goto done;
    codec->get_buffer2 = picture_buffer;
    codec->thread_type = FF_THREAD_SLICE;
    codec->thread_count = atoi(argv[1]);
    if (avcodec_open2(codec, decoder, NULL) < 0)
        goto done;
    while (av_read_frame(format, packet) >= 0) {
        if (packet->stream_index == stream) {
            int status = avcodec_send_packet(codec, packet);
            printf("P %d\n", status);
            if (status >= 0)
                printf("R %d\n", read_frames(codec, frame));
        }
        av_packet_unref(packet);
    }
    int status = avcodec_send_packet(codec, NULL);
    printf("D %d\n", status);
    if (status >= 0)
        printf("R %d\n", read_frames(codec, frame));
    ret = !!ferror(stdout);
done:
    avcodec_free_context(&codec);
    avformat_close_input(&format);
    av_frame_free(&frame);
    av_packet_free(&packet);
    return ret;
}
