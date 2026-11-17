/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/codec_internal.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"

static void word(int value)
{
    uint8_t bytes[4];
    AV_WL32(bytes, value);
    fwrite(bytes, 1, sizeof(bytes), stdout);
}

static int exercise(const char *name)
{
    static const int channels[] = {-1, 0, 1, 2, 3, 6, 8, 9, 14, 15};
    static const int bits[] = {0, 2, 3, 4, 5, 6, 8};
    static const int sizes[] = {0, 1, 2, 7, 8, 12, 27, 28, 32};
    static const uint32_t seeds[] = {3, 0x80000000, 88, 0xfffffff9, 0x00040000,
                                     0xfffc0000, 0x00040004, 89};
    const AVCodec *codec = avcodec_find_decoder_by_name(name);
    if (!codec) return 1;
    const FFCodec *registered_codec = ffcodec(codec);
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    if (!ctx) return 1;
    ctx->extradata = av_mallocz(32 + AV_INPUT_BUFFER_PADDING_SIZE);
    if (!ctx->extradata) return 1;
    for (int a = 0; a < FF_ARRAY_ELEMS(channels); a++) {
        ctx->ch_layout.nb_channels = channels[a];
        const int alignments[] = {-1, 0, 1, 16 * channels[a], 17 * channels[a]};
        for (int b = 0; b < FF_ARRAY_ELEMS(bits); b++) {
            ctx->bits_per_coded_sample = bits[b];
            for (int c = 0; c < FF_ARRAY_ELEMS(alignments); c++) {
                ctx->block_align = alignments[c];
                int pass = a + b + c;
                for (int k = 0; k < FF_ARRAY_ELEMS(seeds); k++)
                    AV_WL32(ctx->extradata + 4 * k, seeds[(k + pass) % FF_ARRAY_ELEMS(seeds)]);
                ctx->extradata_size = sizes[pass % FF_ARRAY_ELEMS(sizes)];
                ctx->sample_fmt = AV_SAMPLE_FMT_NONE;
                memset(ctx->priv_data, 0xa5, registered_codec->priv_data_size);
                word(registered_codec->init(ctx));
                word(ctx->sample_fmt);
                fwrite(ctx->priv_data, 1, registered_codec->priv_data_size, stdout);
                memset(ctx->priv_data, 0x5a, registered_codec->priv_data_size);
                registered_codec->flush(ctx);
                fwrite(ctx->priv_data, 1, registered_codec->priv_data_size, stdout);
            }
        }
    }
    avcodec_free_context(&ctx);
    return ferror(stdout);
}

int main(int argc, char **argv)
{
    av_log_set_level(AV_LOG_QUIET);
    for (int i = 1; i < argc; i++)
        if (exercise(argv[i])) return 1;
    return argc < 2;
}
