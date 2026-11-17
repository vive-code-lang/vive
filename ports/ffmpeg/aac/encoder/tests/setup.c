/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Observe an actual avcodec_open2 call and the initialized channel groups. */
#include "libavcodec/aacenc.h"
#include "libavutil/avassert.h"
#include "libavutil/intfloat.h"
#include "libavutil/opt.h"
#include <inttypes.h>
#include <limits.h>
#include <stdio.h>

static void log_message(void *opaque, int level, const char *format, va_list args)
{
    if (level <= AV_LOG_INFO) {
        printf("log %d ", level);
        vprintf(format, args);
    }
}

static int64_t option(const AVCodecContext *ctx, const char *name)
{
    int64_t value;
    av_assert0(av_opt_get_int(ctx->priv_data, name, 0, &value) == 0);
    return value;
}

static void open_encoder(uint64_t layout, int pce, int rate, int64_t bitrate,
                         int profile, int pns, int ms, int quality)
{
    const AVCodec *codec = avcodec_find_encoder_by_name("aac");
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    av_assert0(codec && ctx && !av_channel_layout_from_mask(&ctx->ch_layout, layout));
    ctx->sample_fmt = AV_SAMPLE_FMT_FLTP;
    ctx->time_base = (AVRational){1, rate};
    ctx->sample_rate = rate;
    ctx->bit_rate = bitrate;
    ctx->profile = profile;
    ctx->global_quality = quality;
    av_assert0(!av_opt_set_int(ctx->priv_data, "aac_pce", pce, 0));
    av_assert0(!av_opt_set_int(ctx->priv_data, "aac_pns", pns, 0));
    av_assert0(!av_opt_set_int(ctx->priv_data, "aac_ms", ms, 0));

    printf("open %"PRIx64" %d %d %"PRId64" %d %d %d %d\n",
           layout, pce, rate, bitrate, profile, pns, ms, quality);
    av_log_set_callback(log_message);
    int rc = avcodec_open2(ctx, codec, NULL);
    av_log_set_callback(av_log_default_callback);
    printf("result %d %d %"PRId64" %d %d %d %d %d %d", rc, avcodec_is_open(ctx),
           ctx->bit_rate, ctx->profile, ctx->frame_size, ctx->initial_padding,
           ctx->global_quality, ctx->ch_layout.nb_channels, ctx->extradata_size);
    for (int i = 0; i < ctx->extradata_size; i++)
        printf(" %02x", ctx->extradata[i]);
    putchar('\n');
    if (!rc) {
        AACEncContext *s = ctx->priv_data;
        printf("options %"PRId64" %"PRId64" %"PRId64" state %d %d %d %08x %08x groups",
               option(ctx, "aac_pce"), option(ctx, "aac_pns"), option(ctx, "aac_ms"),
               s->needs_pce, s->profile, s->samplerate_index, av_float2int(s->lambda),
               (unsigned)s->random_state);
        for (int i = 0; i < s->psy.num_groups; i++)
            printf(" %d/%d", s->chan_map[i + 1], s->psy.group[i].num_ch);
        putchar('\n');
    }
    avcodec_free_context(&ctx);
}

int main(void)
{
    const uint64_t layouts[] = { AV_CH_LAYOUT_MONO, AV_CH_LAYOUT_STEREO, AV_CH_LAYOUT_SURROUND,
        AV_CH_LAYOUT_4POINT0, AV_CH_LAYOUT_5POINT0_BACK, AV_CH_LAYOUT_5POINT1_BACK,
        AV_CH_LAYOUT_7POINT1, AV_CH_LAYOUT_2POINT1, AV_CH_LAYOUT_QUAD, AV_CH_LAYOUT_5POINT1,
        AV_CH_LAYOUT_6POINT1, AV_CH_LAYOUT_HEXADECAGONAL, AV_CH_BOTTOM_FRONT_CENTER };
    const int64_t stereo_cap = 6 * 2 * 48000;
    const int64_t rates[] = { -1, 1, 0, stereo_cap - 1, stereo_cap, stereo_cap + 1,
                              INT32_MAX, INT64_MAX };
    const int profiles[] = { AV_PROFILE_UNKNOWN, AV_PROFILE_AAC_LOW, AV_PROFILE_MPEG2_AAC_LOW,
                              AV_PROFILE_AAC_MAIN, AV_PROFILE_AAC_HE, 31337 };
    const int qualities[] = { -1, 0, 1, 237, INT32_MAX };
    av_log_set_level(AV_LOG_QUIET);
    for (size_t i = 0; i < FF_ARRAY_ELEMS(layouts); i++)
        for (int force = 0; force < 2; force++)
            open_encoder(layouts[i], force, 44100, 0, AV_PROFILE_UNKNOWN, 1, -1, 0);
    for (size_t i = 0; i < FF_ARRAY_ELEMS(rates); i++)
        open_encoder(AV_CH_LAYOUT_STEREO, 0, 48000, rates[i], AV_PROFILE_AAC_LOW, 1, -1, 0);
    for (size_t i = 0; i < FF_ARRAY_ELEMS(profiles); i++)
        for (int pns = -1; pns <= 1; pns++)
            open_encoder(AV_CH_LAYOUT_STEREO, 0, 48000, 128000, profiles[i], pns, -1, 0);
    for (int ms = -1; ms <= 1; ms++) {
        open_encoder(AV_CH_LAYOUT_SURROUND, 0, 44100, 0, AV_PROFILE_AAC_LOW, 0, ms, 0);
        open_encoder(AV_CH_LAYOUT_4POINT0, 0, 44100, 0, AV_PROFILE_AAC_LOW, 0, ms, 0);
    }
    for (size_t i = 0; i < FF_ARRAY_ELEMS(qualities); i++)
        open_encoder(AV_CH_LAYOUT_STEREO, 0, 8000, 48000, AV_PROFILE_AAC_LOW, 0, -1, qualities[i]);
    open_encoder(AV_CH_LAYOUT_MONO, 0, 48001, 64000, AV_PROFILE_AAC_LOW, 0, 0, 0);
}
