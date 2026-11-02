/* Count one original registered I-picture decode with a resident packet. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <valgrind/callgrind.h>
#include "libavcodec/avcodec.h"
#include "libavformat/avformat.h"
#include "libavutil/cpu.h"

static void ok(int result)
{
    if (result < 0) {
        fprintf(stderr, "%s\n", av_err2str(result));
        exit(1);
    }
}

static void pixels(const char *path, const AVFrame *frame)
{
    FILE *f = fopen(path, "wb");
    if (!f || !av_frame_get_plane_buffer((AVFrame *)frame, 0)) exit(2);
    for (int y = 0; y < frame->height; ++y) {
        const uint8_t *row = frame->data[0] + (ptrdiff_t)y * frame->linesize[0];
        if (fwrite(row, 2, frame->width, f) != (size_t)frame->width) exit(2);
    }
    if (fclose(f)) exit(2);
}

int main(int argc, char **argv)
{
    if (argc != 3) return 2;
    AVFormatContext *format = NULL;
    ok(avformat_open_input(&format, argv[1], NULL, NULL));
    ok(avformat_find_stream_info(format, NULL));
    const AVCodec *codec = NULL;
    int index = av_find_best_stream(format, AVMEDIA_TYPE_VIDEO, -1, -1, &codec, 0);
    ok(index);
    if (!codec || strcmp(codec->name, "4xm")) return 3;
    AVPacket *packet = av_packet_alloc();
    AVFrame *prior = av_frame_alloc(), *current = av_frame_alloc();
    AVCodecContext *decoder = avcodec_alloc_context3(codec);
    if (!packet || !prior || !current || !decoder) return 3;
    ok(avcodec_parameters_to_context(decoder, format->streams[index]->codecpar));
    decoder->thread_count = 1;
    if (!strcmp(argv[2], "gray")) decoder->flags |= AV_CODEC_FLAG_GRAY;
    ok(avcodec_open2(decoder, codec, NULL));
    for (;;) {
        ok(av_read_frame(format, packet));
        if (packet->stream_index == index) break;
        av_packet_unref(packet);
    }
    if (packet->size < 12 || (memcmp(packet->data,"ifrm",4) && memcmp(packet->data,"ifr2",4))) return 4;
    ok(avcodec_send_packet(decoder, packet));
    ok(avcodec_receive_frame(decoder, prior));

    CALLGRIND_START_INSTRUMENTATION;
    CALLGRIND_ZERO_STATS;
    int sent = avcodec_send_packet(decoder, packet);
    int got = avcodec_receive_frame(decoder, current);
    CALLGRIND_DUMP_STATS_AT("fourxm-resident-picture");
    CALLGRIND_STOP_INSTRUMENTATION;

    ok(sent); ok(got);
    if (current->pict_type != AV_PICTURE_TYPE_I || prior->pict_type != AV_PICTURE_TYPE_I) return 4;
    printf("%s %.4s %d %dx%d picture %lld first-gray %d cpu-flags %d\n", codec->name, packet->data,
           packet->size, current->width, current->height, (long long)decoder->frame_num,
           !!(decoder->flags & AV_CODEC_FLAG_GRAY), av_get_cpu_flags());
    avcodec_free_context(&decoder);
    avformat_close_input(&format);
    pixels("first-after.raw", prior);
    pixels("current-after.raw", current);
    FILE *wire = fopen("packet-after.bin", "wb");
    if (!wire || fwrite(packet->data, 1, packet->size, wire) != (size_t)packet->size || fclose(wire)) return 5;
    av_frame_free(&prior);av_frame_free(&current);av_packet_free(&packet);
    return 0;
}
