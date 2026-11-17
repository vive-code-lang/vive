/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include "libavcodec/avcodec.h"
#include "libavutil/channel_layout.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"
#include "libavutil/opt.h"

/* Public setup and teardown, including the partially acquired resources that
 * reach the registered close callback on allocation failure. */
int main(void)
{
    const AVCodec *aac = avcodec_find_encoder(AV_CODEC_ID_AAC);
    static const int caps[] = { 128, 4096, 12287, 16384, 65536, 262144, INT_MAX };
    static const int rates[] = { 8000, 44100, 48000, 96000, 12345 };
    static const int profiles[] = { AV_PROFILE_UNKNOWN, AV_PROFILE_AAC_LOW,
                                    AV_PROFILE_MPEG2_AAC_LOW, AV_PROFILE_AAC_MAIN };
    if (!aac)
        return 2;
    av_log_set_level(AV_LOG_QUIET);
    for (int ch = 1; ch <= 6; ch += ch == 1 ? 1 : 4) {
        for (unsigned r = 0; r < sizeof(rates) / sizeof(*rates); r++) {
            for (unsigned p = 0; p < sizeof(profiles) / sizeof(*profiles); p++) {
                for (unsigned c = 0; c < sizeof(caps) / sizeof(*caps); c++) {
                    AVCodecContext *ctx = avcodec_alloc_context3(aac);
                    if (!ctx)
                        return 3;
                    ctx->sample_fmt = AV_SAMPLE_FMT_FLTP;
                    ctx->sample_rate = rates[r];
                    ctx->profile = profiles[p];
                    ctx->global_quality = p & 1 ? 90 : 0;
                    ctx->bit_rate = r & 1 ? 0 : 2000000;
                    av_channel_layout_default(&ctx->ch_layout, ch);
                    av_opt_set_int(ctx->priv_data, "aac_pce", p & 1, 0);
                    av_max_alloc(caps[c]);
                    int result = avcodec_open2(ctx, aac, NULL);
                    av_max_alloc(INT_MAX);
                    int flush = result < 0 ? 0 : avcodec_send_frame(ctx, NULL);
                    printf("%d/%d/%d/%d %d %d %d %d %d %lld %d %d ", ch, rates[r], profiles[p],
                           caps[c], result, flush, avcodec_is_open(ctx), ctx->frame_size,
                           ctx->initial_padding, (long long)ctx->bit_rate, ctx->profile, ctx->extradata_size);
                    for (int i = 0; i < ctx->extradata_size; i++)
                        printf("%02x", ctx->extradata[i]);
                    putchar('\n');
                    avcodec_free_context(&ctx);
                }
            }
        }
    }
    return ferror(stdout);
}
