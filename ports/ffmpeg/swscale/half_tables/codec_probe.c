/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <assert.h>
#include <fenv.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/intreadwrite.h"

static void decode(AVPacket *packet, int planes)
{
    const AVCodec *codec = avcodec_find_decoder(AV_CODEC_ID_PHM);
    assert(codec);
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVFrame *frame = av_frame_alloc();
    assert(ctx && frame && avcodec_open2(ctx, codec, NULL) >= 0);
    assert(avcodec_send_packet(ctx, packet) == 0 && avcodec_receive_frame(ctx, frame) == 0);
    assert(frame->format == (planes == 3 ? AV_PIX_FMT_GBRPF32 : AV_PIX_FMT_GRAYF32));
    for (int p = 0; p < planes; p++)
        for (int y = 0; y < frame->height; y++)
            fwrite(frame->data[p] + (ptrdiff_t)y * frame->linesize[p], 4, frame->width, stdout);
    av_frame_free(&frame);
    avcodec_free_context(&ctx);
}

static void image(int planes, int flip)
{
    const int w = 257, h = 257;
    const AVCodec *codec = avcodec_find_encoder(AV_CODEC_ID_PHM);
    assert(codec);
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVFrame *frame = av_frame_alloc();
    AVPacket *packet = av_packet_alloc();
    assert(ctx && frame && packet);
    ctx->width = frame->width = w;
    ctx->height = frame->height = h;
    ctx->pix_fmt = frame->format = planes == 3 ? AV_PIX_FMT_GBRPF32 : AV_PIX_FMT_GRAYF32;
    ctx->time_base = (AVRational){1, 1};
    assert(avcodec_open2(ctx, codec, NULL) >= 0 && av_frame_get_buffer(frame, 32) == 0);
    uint32_t state = 0x513fc019;
    for (int p = 0; p < planes; p++) {
        if (flip) {
            frame->data[p] += (ptrdiff_t)(h - 1) * frame->linesize[p];
            frame->linesize[p] = -frame->linesize[p];
        }
        for (int y = 0; y < h; y++)
            for (int x = 0; x < w; x++) {
                state = state * 1664525u + 1013904223u;
                AV_WN32(frame->data[p] + (ptrdiff_t)y * frame->linesize[p] + 4*x, state);
            }
    }
    assert(avcodec_send_frame(ctx, frame) == 0 && avcodec_receive_packet(ctx, packet) == 0);
    fwrite(packet->data, 1, packet->size, stdout);
    decode(packet, planes);
    av_packet_unref(packet);

    /* Supply every half pattern directly, including signaling NaNs that a
     * native encoder generally quiets. Exercise both byte orders and scales. */
    char header[64];
    int n = snprintf(header, sizeof(header), "P%c\n%d %d\n%s\n",
                     planes == 3 ? 'H' : 'h', w, h, flip ? "2.0" : "-1.0");
    assert(av_new_packet(packet, n + 2*w*h*planes) == 0);
    memcpy(packet->data, header, n);
    for (int i = 0; i < w*h*planes; i++)
        if (flip) AV_WB16(packet->data + n + 2*i, i); else AV_WL16(packet->data + n + 2*i, i);
    decode(packet, planes);
    av_packet_free(&packet);
    av_frame_free(&frame);
    avcodec_free_context(&ctx);
}

int main(void)
{
    const int modes[] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
    for (unsigned i = 0; i < sizeof(modes)/sizeof(*modes); i++) {
        assert(fesetround(modes[i]) == 0);
        for (int planes = 1; planes <= 3; planes += 2)
            for (int flip = 0; flip < 2; flip++) image(planes, flip);
    }
    return 0;
}
