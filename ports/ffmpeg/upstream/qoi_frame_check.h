/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Invoke the actual registered FFmpeg callbacks with both signs of AVFrame.linesize. */
#include <assert.h>
#include <stdint.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/frame.h"

enum { w = 7, h = 5 };
static int reverse_output;
static uint8_t channel_value(int x, int y, int c)
{
    return (uint8_t)(31 * x + 97 * y + 73 * c);
}

static void reverse_plane(AVFrame *frame)
{
    frame->data[0] += (h - 1) * frame->linesize[0];
    frame->linesize[0] = -frame->linesize[0];
}

static int get_buffer(AVCodecContext *ctx, AVFrame *frame, int flags)
{
    int ret = avcodec_default_get_buffer2(ctx, frame, flags);
    if (ret >= 0 && reverse_output)
        reverse_plane(frame);
    return ret;
}

static void one(int channels, int reverse_input, int reverse_decode)
{
    AVCodecContext *enc = avcodec_alloc_context3(avcodec_find_encoder(AV_CODEC_ID_QOI));
    AVCodecContext *dec = avcodec_alloc_context3(avcodec_find_decoder(AV_CODEC_ID_QOI));
    AVFrame *src = av_frame_alloc(), *dst = av_frame_alloc();
    AVPacket *pkt = av_packet_alloc();
    assert(enc && dec && src && dst && pkt);
    enc->width = src->width = w;
    enc->height = src->height = h;
    enc->pix_fmt = src->format = channels == 4 ? AV_PIX_FMT_RGBA : AV_PIX_FMT_RGB24;
    enc->time_base = (AVRational){1, 25};
    enc->color_trc = AVCOL_TRC_LINEAR;
    enc->thread_count = dec->thread_count = 1;
    dec->thread_type = 0;
    reverse_output = reverse_decode;
    dec->get_buffer2 = get_buffer;
    assert(avcodec_open2(enc, NULL, NULL) == 0 && avcodec_open2(dec, NULL, NULL) == 0);
    assert(av_frame_get_buffer(src, 64) == 0 && src->linesize[0] > w * channels);
    if (reverse_input) reverse_plane(src);
    for (int y = 0; y < h; ++y)
        for (int x = 0; x < w; ++x)
            for (int c = 0; c < channels; ++c)
                src->data[0][y * src->linesize[0] + x * channels + c] = channel_value(x, y, c);
    assert(avcodec_send_frame(enc, src) == 0 && avcodec_receive_packet(enc, pkt) == 0);
    assert(pkt->size >= 23 && pkt->data[12] == channels && pkt->data[13] == 1);
    assert(avcodec_send_packet(dec, pkt) == 0 && avcodec_receive_frame(dec, dst) == 0);
    assert(dst->width == w && dst->height == h && dst->format == enc->pix_fmt &&
           dst->color_trc == AVCOL_TRC_LINEAR && (dst->linesize[0] < 0) == reverse_decode);
    for (int y = 0; y < h; ++y)
        assert(!memcmp(src->data[0] + y * src->linesize[0],
                       dst->data[0] + y * dst->linesize[0], w * channels));
    av_frame_free(&src);
    av_frame_free(&dst);
    av_packet_free(&pkt);
    avcodec_free_context(&enc);
    avcodec_free_context(&dec);
}

int main(void)
{
    for (int c = 3; c <= 4; ++c)
        for (int s = 0; s < 2; ++s)
            for (int d = 0; d < 2; ++d)
                one(c, s, d);
}
