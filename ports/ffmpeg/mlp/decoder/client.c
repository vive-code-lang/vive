/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
 * Replay packet, flush and allocation events against the public decoder.
 * Each response includes its FFmpeg status, channel layout and actual PCM.
 */
#include <inttypes.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/cpu.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/opt.h"

static int fail_buffer;

static int get_buffer(AVCodecContext *ctx, AVFrame *frame, int flags)
{
    if (fail_buffer) {
        fail_buffer = 0;
        return AVERROR(ENOMEM);
    }
    return avcodec_default_get_buffer2(ctx, frame, flags);
}

static void log_message(void *ctx, int level, const char *format, va_list args)
{
    if (level <= AV_LOG_DEBUG)
        vfprintf(stderr, format, args);
}

static AVCodecContext *open_decoder(const AVCodec *codec, const char *layout)
{
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    if (!ctx)
        return NULL;
    ctx->get_buffer2 = get_buffer;
    if ((strcmp(layout, "-") && av_opt_set(ctx->priv_data, "downmix", layout, 0) < 0) ||
        avcodec_open2(ctx, codec, NULL) < 0)
        avcodec_free_context(&ctx);
    return ctx;
}

int main(int argc, char **argv)
{
    uint8_t label[4];
    unsigned int group = 0;
    const AVCodec *codec = (argc == 3 || argc == 4) ? avcodec_find_decoder_by_name(argv[1]) : NULL;
    AVCodecContext *ctx = NULL;
    AVPacket *packet = av_packet_alloc();
    AVFrame *frame = av_frame_alloc();
    if (!codec || !packet || !frame)
        return 2;
    if (argc == 4) {
        unsigned flags = 0;
        if (av_parse_cpu_caps(&flags, argv[3]) < 0)
            return 2;
        av_force_cpu_flags(flags & av_get_cpu_flags());
    }
    av_log_set_callback(log_message);
    while (fread(label, 1, 4, stdin) == 4) {
        uint32_t n = AV_RL32(label);
        if (n == UINT32_MAX) {
            avcodec_free_context(&ctx);
            fprintf(stderr, "group %u\n", ++group);
            printf("group %u\n", group);
            fail_buffer = 0;
            ctx = open_decoder(codec, argv[2]);
            if (!ctx)
                return 3;
        } else if (n == UINT32_MAX - 1) {
            avcodec_flush_buffers(ctx);
        } else if (n == UINT32_MAX - 2) {
            fail_buffer = 1;
        } else {
            int rc;
            if (av_new_packet(packet, n) < 0 || fread(packet->data, 1, n, stdin) != n)
                return 4;
            rc = avcodec_send_packet(ctx, packet);
            printf("send %d %d %d %d %d %d %"PRIu64"\n", rc, ctx->sample_rate, ctx->frame_size,
                   ctx->bits_per_raw_sample, ctx->sample_fmt, ctx->profile,
                   av_channel_layout_subset(&ctx->ch_layout, UINT64_MAX));
            av_packet_unref(packet);
            while ((rc = avcodec_receive_frame(ctx, frame)) == 0) {
                AVFrameSideData *matrix = av_frame_get_side_data(frame, AV_FRAME_DATA_MATRIXENCODING);
                int count = frame->nb_samples * frame->ch_layout.nb_channels *
                            av_get_bytes_per_sample(frame->format);
                printf("frame %d %d %d %d %"PRIu64" %d %d\n", frame->sample_rate, frame->format,
                       frame->nb_samples, frame->flags, av_channel_layout_subset(&frame->ch_layout, UINT64_MAX),
                       matrix ? *(enum AVMatrixEncoding *)matrix->data : -1, count);
                fwrite(frame->extended_data[0], 1, count, stdout);
                av_frame_unref(frame);
            }
            printf("receive %d\n", rc);
        }
    }
    av_frame_free(&frame);
    av_packet_free(&packet);
    avcodec_free_context(&ctx);
    return ferror(stdin) || ferror(stdout);
}
