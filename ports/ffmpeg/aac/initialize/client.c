/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/aac/aacdec.h"
#include "libavcodec/avcodec.h"
#include "libavutil/mem.h"

static void refused_dsp(int fixed)
{
    AVCodecContext *ctx = avcodec_alloc_context3(NULL);
    AACDecContext *ac = av_mallocz(sizeof(*ac));
    ctx->priv_data = ac;
    av_max_alloc(1);
    int result = fixed ? ff_aac_decode_init_fixed(ctx) : ff_aac_decode_init_float(ctx);
    av_max_alloc(SIZE_MAX);
    printf("dsp %d %d %d %d %d %d %d\n", fixed, result, ctx->sample_fmt, ac->is_fixed,
           !!ac->dsp.apply_ltp, !!ac->proc.decode_spectrum_and_dequant, !!ac->fdsp);
    av_freep(&ctx->priv_data);
    avcodec_free_context(&ctx);
}

static void open_decoder(const char *name, const uint8_t *config, int size, int flags, size_t allocation)
{
    const AVCodec *codec = avcodec_find_decoder_by_name(name);
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    ctx->flags |= flags;
    ctx->thread_count = 1;
    if (size) {
        ctx->extradata = av_mallocz(size + AV_INPUT_BUFFER_PADDING_SIZE);
        memcpy(ctx->extradata, config, size);
        ctx->extradata_size = size;
    }
    av_max_alloc(allocation);
    int first = avcodec_open2(ctx, codec, NULL);
    av_max_alloc(SIZE_MAX);
    int retry = first < 0 ? avcodec_open2(ctx, codec, NULL) : first;
    printf("%s %d %d %d %d %d %d %d %d\n", name, first, retry, ctx->sample_fmt, ctx->profile,
           ctx->sample_rate, ctx->ch_layout.nb_channels, ctx->frame_size, ctx->extradata_size);
    avcodec_free_context(&ctx);
}

int main(void)
{
    static const char *const names[] = { "aac", "aac_fixed", "aac_latm" };
    static const uint8_t configs[][3] = { { 0 }, {0x12,0x10}, {0x11,0x88}, {0xff,0xff,0xff} };
    static const int sizes[] = { 0, 2, 2, 3 };
    static const size_t allocations[] = { 64, 2048, SIZE_MAX };
    av_log_set_level(AV_LOG_QUIET);
    refused_dsp(0);
    refused_dsp(1);
    for (int mode = 0; mode < 2; mode++)
        for (int k = 0; k < 3; k++)
            for (int i = 0; i < 4; i++)
                for (int a = 0; a < 3; a++)
                    open_decoder(names[k], configs[i], sizes[i], mode ? AV_CODEC_FLAG_BITEXACT : 0, allocations[a]);
    return ferror(stdout);
}
