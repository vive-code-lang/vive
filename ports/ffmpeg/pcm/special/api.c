/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdlib.h>
#include "libavcodec/avcodec.h"

static int open_pcm(AVCodecContext *ctx, const AVCodec *codec, AVDictionary **options)
{
    const char *bits = getenv("PCM_CODED_BITS");
    if (bits)
        ctx->bits_per_coded_sample = atoi(bits);
    return avcodec_open2(ctx, codec, options);
}
#define avcodec_open2 open_pcm
#include "../api.c"
