/* Keep original decoded video frames and the first coded packet across both contexts' teardown. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavformat/avformat.h"
#include "libavutil/error.h"
#include "libavutil/pixdesc.h"

enum { MAX_FRAMES = 512 };
static AVFrame *kept[MAX_FRAMES];
static int count;
static void drain(AVCodecContext *decoder)
{
    for (;;) {
        AVFrame *frame = av_frame_alloc();
        int rc = avcodec_receive_frame(decoder, frame);
        if (rc == AVERROR(EAGAIN) || rc == AVERROR_EOF) { av_frame_free(&frame); return; }
        if (rc < 0 || count == MAX_FRAMES || frame->format != AV_PIX_FMT_YUV410P) exit(7);
        kept[count++] = frame;
    }
}
int main(int argc, char **argv)
{
    if (argc != 3) return 2;
    AVFormatContext *input = NULL;
    AVPacket *packet = av_packet_alloc(), *first = NULL;
    int packets = 0;
    if (avformat_open_input(&input, argv[1], NULL, NULL) < 0 || avformat_find_stream_info(input, NULL) < 0) return 3;
    const AVCodec *codec = NULL;
    int video = av_find_best_stream(input, AVMEDIA_TYPE_VIDEO, -1, -1, &codec, 0);
    if (video < 0 || !codec || strcmp(codec->name, "vcr1")) return 4;
    AVCodecContext *decoder = avcodec_alloc_context3(codec);
    if (avcodec_parameters_to_context(decoder, input->streams[video]->codecpar) < 0 || avcodec_open2(decoder, codec, NULL) < 0) return 5;
    while (av_read_frame(input, packet) >= 0) {
        if (packet->stream_index == video) {
            if (!first) first = av_packet_clone(packet);
            if (avcodec_send_packet(decoder, packet) < 0) return 6;
            packets++; drain(decoder);
        }
        av_packet_unref(packet);
    }
    if (avcodec_send_packet(decoder, NULL) < 0) return 8;
    drain(decoder); av_packet_free(&packet);
    avformat_close_input(&input); avcodec_free_context(&decoder);
    FILE *held = fopen(argv[2], "wb");
    if (!held || !first || fwrite(first->data, 1, first->size, held) != (size_t)first->size) return 9;
    if (fclose(held)) return 9;
    fprintf(stderr, "packets=%d frames=%d held_packet=%d\n", packets,count,first->size);
    av_packet_free(&first);
    for (int i = 0; i < count; i++) {
        AVFrame *frame = kept[i];
        for (int p = 0; p < 3; p++) {
            int width = p ? (frame->width + 3) / 4 : frame->width;
            int height = p ? (frame->height + 3) / 4 : frame->height;
            for (int y=0; y<height; y++)
                if (fwrite(frame->data[p]+(ptrdiff_t)y*frame->linesize[p],1,width,stdout) != (size_t)width) return 10;
        }
        av_frame_free(&kept[i]);
    }
    return ferror(stdout) ? 11 : 0;
}
