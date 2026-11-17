/* Decode one aprn elementary packet and write its visible Bayer samples. */
#include <limits.h>
#include <stdio.h>
#include "libavcodec/avcodec.h"
#include "libavutil/log.h"

int main(int argc, char **argv)
{
    if (argc != 2)
        return 1;
    FILE *input = fopen(argv[1], "rb");
    if (!input)
        return 1;
    fseek(input, 0, SEEK_END);
    long size = ftell(input);
    rewind(input);
    const AVCodec *decoder = avcodec_find_decoder(AV_CODEC_ID_PRORES_RAW);
    AVCodecContext *ctx = avcodec_alloc_context3(decoder);
    AVPacket *packet = av_packet_alloc();
    AVFrame *frame = av_frame_alloc();
    if (!decoder || !ctx || !packet || !frame || size < 0 || size > INT_MAX ||
        av_new_packet(packet, (int)size) < 0 || fread(packet->data, 1, size, input) != (size_t)size)
        return 1;
    fclose(input);
    ctx->codec_tag = MKTAG('a', 'p', 'r', 'n');
    ctx->thread_count = 1;
    av_log_set_level(AV_LOG_ERROR);
    if (avcodec_open2(ctx, decoder, NULL) < 0 || avcodec_send_packet(ctx, packet) < 0 ||
        avcodec_receive_frame(ctx, frame) < 0 || frame->format != AV_PIX_FMT_BAYER_RGGB16)
        return 1;
    size_t row = (size_t)frame->width * 2;
    for (int y = 0; y < frame->height; y++)
        if (fwrite(frame->data[0] + (ptrdiff_t)y * frame->linesize[0], 1, row, stdout) != row)
            return 1;
    av_frame_free(&frame);
    av_packet_free(&packet);
    avcodec_free_context(&ctx);
    return 0;
}
