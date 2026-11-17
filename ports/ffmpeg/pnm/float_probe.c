/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <stdio.h>
#include <string.h>
#include <libavcodec/avcodec.h>

static int observe(int encode, const char *name, uint32_t bits)
{
    const AVCodec *codec = encode ? avcodec_find_encoder_by_name(name) : avcodec_find_decoder_by_name(name);
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVFrame *frame = av_frame_alloc();
    AVPacket *packet = av_packet_alloc();
    int ret;
    if (!codec || !ctx || !frame || !packet)
        return 2;
    ctx->width = ctx->height = 1;
    ctx->pix_fmt = AV_PIX_FMT_GRAYF32;
    ctx->time_base = (AVRational){1, 1};
    if (avcodec_open2(ctx, codec, NULL) < 0)
        return 2;
    if (encode) {
        frame->width = frame->height = 1;
        frame->format = ctx->pix_fmt;
        if (av_frame_get_buffer(frame, 0) < 0)
            return 2;
        memcpy(frame->data[0], &bits, 4);
        feclearexcept(FE_ALL_EXCEPT);
        if (avcodec_send_frame(ctx, frame) < 0 || avcodec_receive_packet(ctx, packet) < 0)
            return 2;
        ret = fetestexcept(FE_ALL_EXCEPT);
        fwrite(packet->data, 1, packet->size, stdout);
    } else {
        const int half = !strcmp(name, "phm");
        const char *header = half ? "Ph\n1 1\n-3\n" : "Pf\n1 1\n-3\n";
        int len = strlen(header), width = half ? 2 : 4;
        if (av_new_packet(packet, len + width) < 0)
            return 2;
        memcpy(packet->data, header, len);
        for (int b = 0; b < width; b++)
            packet->data[len+b] = bits >> (8*b);
        feclearexcept(FE_ALL_EXCEPT);
        if (avcodec_send_packet(ctx, packet) < 0 || avcodec_receive_frame(ctx, frame) < 0)
            return 2;
        ret = fetestexcept(FE_ALL_EXCEPT);
        fwrite(frame->data[0], 1, 4, stdout);
    }
    fwrite(&ret, sizeof(ret), 1, stdout);
    av_packet_free(&packet);
    av_frame_free(&frame);
    avcodec_free_context(&ctx);
    return 0;
}

int main(void)
{
    static const uint32_t words[] = {0, 0x80000000, 0x3f800000, 0x3f801100, 0xbf801100,
        0x3f801000, 0x387fffff, 0x38800000, 0x33000001, 0x80000001, 0x477ff000, 0x47800000,
        0xbf800001, 0x7f800000, 0x7f800101, 0x7fc12340};
    static const uint16_t halves[] = {0, 0x8000, 1, 0x3c01, 0xbc01, 0x7c00, 0x7c01, 0xfe01};
    static const int modes[] = {FE_TONEAREST, FE_TOWARDZERO, FE_UPWARD, FE_DOWNWARD};
    for (unsigned m = 0; m < FF_ARRAY_ELEMS(modes); m++) {
        if (fesetround(modes[m])) return 2;
        for (unsigned i = 0; i < FF_ARRAY_ELEMS(words); i++)
            if (observe(1, "phm", words[i]) || observe(0, "pfm", words[i])) return 2;
        for (unsigned i = 0; i < FF_ARRAY_ELEMS(halves); i++)
            if (observe(0, "phm", halves[i])) return 2;
    }
    return 0;
}
