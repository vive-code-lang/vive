/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Observe public AVCodec option negotiation, optional encoded packets and
 * STREAMINFO before writing samples and after flushing the encoder. */
#include <inttypes.h>
#include <stdarg.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/opt.h"

static void hex(const uint8_t *data, size_t size)
{
    for (size_t i = 0; i < size; ++i)
        printf("%02x", data[i]);
}

static void diagnostic(void *ctx, int level, const char *format, va_list args)
{
    if (level <= AV_LOG_WARNING) {
        fprintf(stderr, "%d ", level);
        vfprintf(stderr, format, args);
    }
}

int main(void)
{
    static const char *options[] = {
        "lpc_type", "min_prediction_order", "max_prediction_order",
        "prediction_order_method", "min_partition_order", "max_partition_order",
    };
    const AVCodec *codec = avcodec_find_encoder(AV_CODEC_ID_FLAC);
    int level, rate, block, fmt, bits, experimental, samples;
    char layout[80], settings[256];
    av_log_set_level(AV_LOG_WARNING);
    av_log_set_callback(diagnostic);
    while (scanf("%d %d %d %d %d %d %79s %255s %d", &level, &rate, &block, &fmt, &bits,
                 &experimental, layout, settings, &samples) == 9) {
        AVCodecContext *ctx = avcodec_alloc_context3(codec);
        AVPacket *packet = av_packet_alloc();
        ctx->compression_level = level;
        ctx->sample_rate = rate;
        ctx->time_base = (AVRational){1, rate > 0 ? rate : 1};
        ctx->frame_size = block;
        ctx->sample_fmt = fmt == 16 ? AV_SAMPLE_FMT_S16 : AV_SAMPLE_FMT_S32;
        ctx->bits_per_raw_sample = bits;
        ctx->strict_std_compliance = experimental ? FF_COMPLIANCE_EXPERIMENTAL : FF_COMPLIANCE_NORMAL;
        if (av_channel_layout_from_string(&ctx->ch_layout, layout) < 0)
            return 1;
        if (strcmp(settings, "-") && av_set_options_string(ctx->priv_data, settings, "=", ",") < 0)
            return 2;
        int result = avcodec_open2(ctx, codec, NULL);
        printf("%d", result);
        if (result == 0) {
            printf(" %d %d ", ctx->frame_size, ctx->bits_per_raw_sample);
            hex(ctx->extradata, ctx->extradata_size);
            for (unsigned i = 0; i < sizeof(options) / sizeof(*options); ++i) {
                int64_t value;
                if (av_opt_get_int(ctx->priv_data, options[i], 0, &value) < 0)
                    return 3;
                printf(" %" PRId64, value);
            }
            if (samples) {
                AVFrame *frame = av_frame_alloc();
                frame->format = ctx->sample_fmt;
                frame->nb_samples = samples;
                frame->sample_rate = rate;
                if (av_channel_layout_copy(&frame->ch_layout, &ctx->ch_layout) < 0 ||
                    av_frame_get_buffer(frame, 0) < 0 ||
                    av_samples_set_silence(frame->extended_data, 0, samples,
                                           ctx->ch_layout.nb_channels, ctx->sample_fmt) < 0 ||
                    avcodec_send_frame(ctx, frame) < 0 || avcodec_receive_packet(ctx, packet) < 0)
                    return 4;
                putchar(' ');
                hex(packet->data, packet->size);
                av_packet_unref(packet);
                av_frame_free(&frame);
            }
            if (avcodec_send_frame(ctx, NULL) < 0 || avcodec_receive_packet(ctx, packet) < 0)
                return 5;
            size_t size;
            const uint8_t *side = av_packet_get_side_data(packet, AV_PKT_DATA_NEW_EXTRADATA, &size);
            if (!side)
                return 6;
            putchar(' ');
            hex(side, size);
        }
        putchar('\n');
        av_packet_free(&packet);
        avcodec_free_context(&ctx);
    }
    return ferror(stdin) || ferror(stdout);
}
