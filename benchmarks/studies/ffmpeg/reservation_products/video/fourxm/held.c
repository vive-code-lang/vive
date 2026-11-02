#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavformat/avformat.h"
#include "libavutil/mem.h"
#include "libavutil/pixdesc.h"

typedef struct {
    AVFrame **frames;
    int count;
    FILE *live;
    FILE *history;
} Holds;

static int pixels(FILE *file, const AVFrame *frame)
{
    if (!av_frame_get_plane_buffer(frame, 0))
        return AVERROR(EFAULT);
    for (int y = 0; y < frame->height; y++) {
        const uint8_t *row = frame->data[0] + (ptrdiff_t)y * frame->linesize[0];
        if (fwrite(row, 2, frame->width, file) != (size_t)frame->width)
            return AVERROR(EIO);
    }
    return 0;
}

static int receive(AVCodecContext *decoder, AVFrame *frame, Holds *held, int packet)
{
    int ret;
    while ((ret = avcodec_receive_frame(decoder, frame)) >= 0) {
        if (pixels(held->live, frame) < 0)
            return AVERROR(EIO);
        AVFrame *ref = av_frame_clone(frame);
        if (!ref)
            return AVERROR(ENOMEM);
        if (av_dynarray_add_nofree(&held->frames, &held->count, ref) < 0) {
            av_frame_free(&ref);
            return AVERROR(ENOMEM);
        }
        fprintf(held->history, "frame %d packet %d %c %s %dx%d stride %d\n", held->count - 1, packet,
                av_get_picture_type_char(frame->pict_type), av_get_pix_fmt_name(frame->format),
                frame->width, frame->height, frame->linesize[0]);
        av_frame_unref(frame);
    }
    return ret;
}

int main(int argc, char **argv)
{
    if (argc != 2)
        return 2;
    FILE *history = fopen("history.txt", "w");
    FILE *live = fopen("live.raw", "wb");
    FILE *coded = fopen("packets.bin", "wb");
    FILE *after = fopen("after.raw", "wb");
    FILE *first_data = fopen("first-after.bin", "wb");
    if (!history || !live || !coded || !after || !first_data)
        return 3;
    AVFormatContext *format = NULL;
    const AVCodec *codec = NULL;
    AVCodecContext *decoder = NULL;
    AVPacket *packet = av_packet_alloc(), *first = NULL;
    AVFrame *frame = av_frame_alloc();
    Holds held = { .live = live, .history = history };
    int status = avformat_open_input(&format, argv[1], NULL, NULL);
    if (status < 0 || (status = avformat_find_stream_info(format, NULL)) < 0)
        return 4;
    int stream = av_find_best_stream(format, AVMEDIA_TYPE_VIDEO, -1, -1, &codec, 0);
    if (stream < 0 || strcmp(codec->name, "4xm") || !packet || !frame)
        return 5;
    decoder = avcodec_alloc_context3(codec);
    if (!decoder || avcodec_parameters_to_context(decoder, format->streams[stream]->codecpar) < 0)
        return 6;
    decoder->thread_count = 1;
    if (avcodec_open2(decoder, codec, NULL) < 0)
        return 7;
    fprintf(history, "decoder %s extra %d\n", codec->name, decoder->extradata_size);
    int packets = 0;
    while ((status = av_read_frame(format, packet)) >= 0) {
        if (packet->stream_index == stream) {
            if (!first && !(first = av_packet_clone(packet)))
                return 8;
            if (fwrite(packet->data, 1, packet->size, coded) != (size_t)packet->size)
                return 9;
            int consumed = avcodec_send_packet(decoder, packet);
            int drained = receive(decoder, frame, &held, packets);
            fprintf(history, "packet %d %.4s %d send %d receive %d\n", packets++, packet->data, packet->size, consumed, drained);
        }
        av_packet_unref(packet);
    }
    int flush = avcodec_send_packet(decoder, NULL);
    int drained = receive(decoder, frame, &held, packets);
    fprintf(history, "end packets %d frames %d input %d flush %d %d\n", packets, held.count, status, flush, drained);
    av_packet_free(&packet);
    av_frame_free(&frame);
    avcodec_free_context(&decoder);
    avformat_close_input(&format);
    for (int i = 0; i < held.count; i++) {
        if (pixels(after, held.frames[i]) < 0)
            return 10;
        av_frame_free(&held.frames[i]);
    }
    av_free(held.frames);
    if (!first || fwrite(first->data, 1, first->size, first_data) != (size_t)first->size)
        return 11;
    av_packet_free(&first);
    if (fclose(live) || fclose(after) || fclose(coded) || fclose(first_data) || fclose(history))
        return 12;
    return held.count ? 0 : 13;
}
