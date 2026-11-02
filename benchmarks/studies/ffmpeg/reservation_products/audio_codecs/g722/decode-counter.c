#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <valgrind/callgrind.h>
#include "libavcodec/avcodec.h"
#include "libavutil/cpu.h"
#include "libavutil/opt.h"

int main(int argc, char **argv)
{
    if (argc != 4) return 2;
    const int width = atoi(argv[1]), count = atoi(argv[2]);
    if (!strcmp(argv[3], "scalar")) av_force_cpu_flags(0);
    const AVCodec *codec = avcodec_find_decoder_by_name("g722");
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVFrame *frame = av_frame_alloc();
    AVPacket *packet = av_packet_alloc();
    AVDictionary *opts = NULL;
    if (!codec || !ctx || !frame || !packet) return 2;
    av_dict_set_int(&opts, "bits_per_codeword", width, 0);
    int rc = avcodec_open2(ctx, codec, &opts);
    av_dict_free(&opts);
    if (rc < 0) return 3;
    for (int n = 0; n < count; n++) {
        if (av_new_packet(packet, 1024) < 0 || fread(packet->data, 1, 1024, stdin) != 1024) return 4;
        CALLGRIND_TOGGLE_COLLECT;
        rc = avcodec_send_packet(ctx, packet);
        int ret = avcodec_receive_frame(ctx, frame);
        CALLGRIND_TOGGLE_COLLECT;
        av_packet_unref(packet);
        if (rc || ret || frame->nb_samples != 2048) return 5;
        if (fwrite(frame->data[0], 1, 4096, stdout) != 4096) return 6;
        av_frame_unref(frame);
    }
    av_frame_free(&frame); av_packet_free(&packet); avcodec_free_context(&ctx);
    return 0;
}
