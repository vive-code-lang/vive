/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"

enum Format { PSX, PSXC, XA, XMD, AFC, DTK, THP, THP_LE, N64, MTAF };
static const char *const codecs[] = {
    "adpcm_psx", "adpcm_psxc", "adpcm_xa", "adpcm_xmd", "adpcm_afc",
    "adpcm_dtk", "adpcm_thp", "adpcm_thp_le", "adpcm_n64", "adpcm_mtaf"
};
static int refuse;
static int get_buffer(AVCodecContext *ctx, AVFrame *frame, int flags)
{
    if (refuse) {
        refuse = 0;
        return AVERROR(ENOMEM);
    }
    int ret = avcodec_default_get_buffer2(ctx, frame, flags);
    if (ret >= 0)
        for (int ch = 0; ch < ctx->ch_layout.nb_channels; ch++)
            memset(frame->extended_data[ch], 0xa5, frame->linesize[0]);
    return ret;
}

static void number(int64_t v)
{
    uint8_t wire[8];
    AV_WL64(wire, v);
    fwrite(wire, 1, sizeof(wire), stdout);
}

static void record(const AVFrame *f)
{
    number(f->format); number(f->pts); number(f->nb_samples);
    for (int ch = 0; ch < f->ch_layout.nb_channels; ch++)
        for (int n = 0; n < f->nb_samples; n++) {
            uint8_t word[2];
            AV_WL16(word, ((int16_t *)f->extended_data[ch])[n]);
            fwrite(word, 1, 2, stdout);
        }
}

static void word(uint8_t *p, int value, int big)
{
    if (big) AV_WB16(p, value); else AV_WL16(p, value);
}

/* A second N64 vector pair deliberately differs from the first one. */
static void extra(AVCodecContext *ctx, int fmt, int variant, int channels)
{
    int size = 0;
    if (fmt == AFC && variant) size = 1;
    if ((fmt == THP || fmt == THP_LE) && variant)
        size = variant == 2 ? 32 * channels - 1 : 32 * channels;
    if (fmt == N64 && variant) {
        const int sizes[] = {0, 70, 23, 4, 6};
        size = sizes[variant];
    }
    if (!size) return;
    uint8_t *p = av_mallocz(size + AV_INPUT_BUFFER_PADDING_SIZE);
    ctx->extradata = p; ctx->extradata_size = size;
    for (int i = 0; i < size; i++) p[i] = 227 * i + 31;
    if (fmt == AFC) p[0] = variant == 1 ? 32 : 7;
    if (fmt == N64) {
        AV_WB16(p, 1); AV_WB16(p+2, 2);
        if (size >= 6) AV_WB16(p+4, variant == 4 ? 9 : 2);
    }
    if (fmt == THP || fmt == THP_LE)
        for (int i = 0; i+1 < size; i += 2)
            word(p+i, i * 211 - 3500, fmt == THP);
}

static int nominal(int fmt, int channels, int variant)
{
    switch (fmt) {
    case PSX: return 16 * channels * 6;
    case PSXC: return (variant ? channels * 9 + 1 : channels * 9) * 3;
    case XA: return 256;
    case XMD: return 63 * channels;
    case AFC: return 54 * channels;
    case DTK: return 96;
    case THP: case THP_LE: return 24*channels + (variant ? 0 : 8 + 36*channels);
    case N64: return 54;
    default: return (16+36) * (channels / 2);
    }
}

static void fill(AVPacket *pkt, int fmt, int channels, int variant, int k, int align)
{
    int size = pkt->size;
    uint8_t *p = pkt->data;
    for (int i = 0; i < size; i++) p[i] = i*97 + k*43 + (i>>2)*17;
    if (fmt == PSX || fmt == PSXC) {
        int unit = fmt == PSX ? 16 : 1 + (align-1)/channels;
        for (int i = 0; i < size; i += unit) {
            p[i] = ((i/unit+k)%5<<4) | ((i/unit*7+k)%16);
            if (fmt == PSX && i+1 < size) p[i+1] = (i/unit+k)%8;
        }
        if (k == 4 && size > unit) p[unit] = 0xf4;
    }
    if ((fmt == THP || fmt == THP_LE) && !variant && size >= 8) {
        int samples = k == 4 ? 9000 : k == 1 ? 29 : k == 5 ? 27 : 42;
        if (fmt == THP) AV_WB32(p+4, samples); else AV_WL32(p+4, samples);
        for (int i = 0; i < 16*channels && 10+2*i <= size; i++)
            word(p+8+2*i, i*673 + 193 - k*17, fmt == THP);
    }
}

static int exercise(int fmt, int channels, int variant)
{
    const AVCodec *codec = avcodec_find_decoder_by_name(codecs[fmt]);
    if (!codec) return 1;
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVPacket *packet = av_packet_alloc();
    AVFrame *frame = av_frame_alloc(), *held = NULL;
    if (!ctx || !packet || !frame) return 2;
    ctx->sample_rate = 32000;
    av_channel_layout_default(&ctx->ch_layout, channels);
    ctx->get_buffer2 = get_buffer;
    if (fmt == PSX) ctx->block_align = variant ? 0 : channels*32;
    if (fmt == PSXC) ctx->block_align = channels*9 + !!variant;
    if (fmt == MTAF && variant) ctx->block_align = 41*(channels/2);
    extra(ctx, fmt, variant, channels);
    int ret = avcodec_open2(ctx, codec, NULL);
    number(fmt); number(channels); number(variant); number(ret);
    if (ret < 0) return 3;
    int base = nominal(fmt, channels, variant);
    const int sizes[] = {base, base + 3, 1, base, base, base - 1, base, base};
    int seen = 0;
    for (int k = 0; k < (int)(sizeof(sizes) / sizeof(sizes[0])); k++) {
        if (k == 6) avcodec_flush_buffers(ctx);
        if (av_new_packet(packet, sizes[k]) < 0) return 4;
        fill(packet, fmt, channels, variant, k, ctx->block_align);
        packet->pts = 127+k;
        refuse = k == 3;
        ret = avcodec_send_packet(ctx, packet);
        number(sizes[k]); number(ret);
        av_packet_unref(packet);
        while ((ret = avcodec_receive_frame(ctx, frame)) >= 0) {
            record(frame);
            if (!held && !(held = av_frame_clone(frame))) return 5;
            seen++;
            av_frame_unref(frame);
        }
        number(ret);
    }
    number(avcodec_send_packet(ctx, NULL));
    number(avcodec_receive_frame(ctx, frame));
    avcodec_free_context(&ctx);
    av_packet_free(&packet);
    av_frame_free(&frame);
    if (held) {
        record(held);
        av_frame_free(&held);
    }
    int invalid_extra = (fmt == THP || fmt == THP_LE) && variant == 2;
    invalid_extra |= fmt == N64 && variant == 4;
    return invalid_extra ? (seen != 0) : (seen < 4);
}

int main(int argc, char **argv)
{
    const int channels[][3] = {
        {1,2,8}, {1,2,8}, {1,2}, {1,2}, {1,2,6}, {2},
        {1,2,14}, {1,2,14}, {1}, {2,4,8}
    };
    const int variants[] = {2,2,1,1,3,1,3,3,5,2};
    int first = argc > 1 ? atoi(argv[1]) : PSX;
    int last = argc > 2 ? atoi(argv[2]) : MTAF;
    av_log_set_level(AV_LOG_QUIET);
    for (int fmt = first; fmt <= last; fmt++)
        for (int c = 0; c < 3 && channels[fmt][c]; c++)
            for (int v = 0; v < variants[fmt]; v++) {
                int ret = exercise(fmt, channels[fmt][c], v);
                if (ret) {
                    fprintf(stderr, "%s channels=%d variant=%d error=%d\n",
                            codecs[fmt], channels[fmt][c], v, ret);
                    return ret;
                }
            }
    return ferror(stdout) != 0;
}
