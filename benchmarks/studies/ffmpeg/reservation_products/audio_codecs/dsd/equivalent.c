#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/channel_layout.h"
#include "libavutil/frame.h"

static uint8_t reverse_byte(uint8_t x)
{
    unsigned y = 0;
    for (int bit = 0; bit < 8; ++bit)
        y = (y << 1) | ((x >> bit) & 1);
    return y;
}

/* The input is the producer's 2-channel MSB-first interleaved raw recording. */
int main(int argc, char **argv)
{
    if (argc != 4)
        return 2;
    const char *name = argv[1];
    const int lsb = strstr(name, "lsbf") != NULL;
    const int planar = strstr(name, "planar") != NULL;
    const AVCodec *codec = avcodec_find_decoder_by_name(name);
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVFrame *frame = av_frame_alloc();
    AVPacket *packet = av_packet_alloc();
    AVPacket *held_packet = av_packet_alloc();
    AVFrame *held_frame = NULL;
    FILE *source = fopen(argv[2], "rb");
    FILE *hold = fopen(argv[3], "wb");
    const size_t spans[] = {7, 4096, 31, 2048, 13, 127};
    uint8_t raw[8192];
    size_t packets = 0, samples = 0;
    if (!source || !hold || !ctx || !frame || !packet || !held_packet)
        return 3;
    ctx->sample_rate = 352800;
    ctx->thread_count = 1;
    av_channel_layout_default(&ctx->ch_layout, 2);
    if (avcodec_open2(ctx, codec, NULL) < 0)
        return 4;
    for (;;) {
        size_t n = fread(raw, 2, spans[packets % 6], source);
        if (!n)
            break;
        if (av_new_packet(packet, (int)(2*n)) < 0)
            return 5;
        for (size_t i = 0; i < n; ++i) {
            for (int channel = 0; channel < 2; ++channel) {
                uint8_t value = raw[2*i+channel];
                packet->data[planar ? channel*n + i : 2*i + channel] = lsb ? reverse_byte(value) : value;
            }
        }
        if (packets == 0 && av_packet_ref(held_packet, packet) < 0)
            return 6;
        if (avcodec_send_packet(ctx, packet) < 0 || avcodec_receive_frame(ctx, frame) < 0 ||
            frame->format != AV_SAMPLE_FMT_FLTP || frame->nb_samples != (int)n)
            return 7;
        if (!held_frame) held_frame = av_frame_clone(frame);
        for (int i = 0; i < frame->nb_samples; ++i) {
            float stereo[2] = {((float *)frame->extended_data[0])[i], ((float *)frame->extended_data[1])[i]};
            if (fwrite(stereo, sizeof(float), 2, stdout) != 2)
                return 8;
        }
        samples += n;
        packets++;
        av_frame_unref(frame);
        av_packet_unref(packet);
    }
    fclose(source);
    if (avcodec_send_packet(ctx, NULL) < 0 || avcodec_receive_frame(ctx, frame) != AVERROR_EOF)
        return 9;
    avcodec_free_context(&ctx);
    if (!held_frame || fwrite(held_packet->data, 1, held_packet->size, hold) != (size_t)held_packet->size)
        return 10;
    for (int channel = 0; channel < 2; ++channel)
        if (fwrite(held_frame->extended_data[channel], sizeof(float), held_frame->nb_samples, hold) != (size_t)held_frame->nb_samples)
            return 11;
    fprintf(stderr, "%s packets=%zu samples=%zu held_packet=%d held_frame=%d held_channels=%d\n", name, packets, samples, held_packet->size, held_frame->nb_samples, held_frame->ch_layout.nb_channels);
    av_frame_free(&held_frame);
    av_frame_free(&frame);
    av_packet_free(&held_packet);
    av_packet_free(&packet);
    return fclose(hold) != 0;
}
