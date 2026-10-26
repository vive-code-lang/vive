/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include "libavcodec/avcodec.h"
#include "libavutil/opt.h"

static void log_state(const AVCodecContext *ctx, const char *op, int rc)
{
    fprintf(stderr, "AES_STATE %s %d %d %d %d %d %" PRIx64 " %" PRId64 "\n", op, rc,
            ctx->sample_fmt, ctx->bits_per_raw_sample, ctx->sample_rate, ctx->ch_layout.nb_channels,
            ctx->ch_layout.u.mask, ctx->bit_rate);
}

static int aes_open(AVCodecContext *ctx, const AVCodec *codec, AVDictionary **options)
{
    ctx->strict_std_compliance = FF_COMPLIANCE_EXPERIMENTAL;
    const char *bits = getenv("AES3_BITS");
    if (bits && av_codec_is_encoder(codec))
        ctx->bits_per_raw_sample = atoi(bits);
    const char *mode = getenv("AES3_NON_PCM");
    if (mode && av_codec_is_decoder(codec))
        av_opt_set_int(ctx->priv_data, "non_pcm_mode", atoi(mode), 0);
    int rc = avcodec_open2(ctx, codec, options);
    log_state(ctx, "open", rc);
    return rc;
}

static int aes_send(AVCodecContext *ctx, const AVPacket *p)
{
    int rc = avcodec_send_packet(ctx, p);
    log_state(ctx, "send", rc);
    return rc;
}

static int aes_receive(AVCodecContext *ctx, AVFrame *frame)
{
    int rc = avcodec_receive_frame(ctx, frame);
    log_state(ctx, "receive", rc);
    return rc;
}

static int aes_send_frame(AVCodecContext *ctx, const AVFrame *frame)
{
    static int index;
    const char *fail = getenv("AES3_FAIL_ENCODE_AT");
    if (fail) {
        if (index == atoi(fail))
            setenv("VIVE_AES3_NARROW", "encode", 1);
        else
            unsetenv("VIVE_AES3_NARROW");
    }
    ++index;
    return avcodec_send_frame(ctx, frame);
}

#define avcodec_send_frame aes_send_frame
#define avcodec_open2 aes_open
#define avcodec_send_packet aes_send
#define avcodec_receive_frame aes_receive
#include "../disc/api.c"
