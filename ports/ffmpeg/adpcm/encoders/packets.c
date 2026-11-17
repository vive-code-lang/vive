/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/opt.h"
#include "libavutil/samplefmt.h"

static const char *const names[] = {
    "adpcm_ima_wav", "adpcm_ima_qt", "adpcm_ima_amv", "adpcm_ima_apm",
    "adpcm_ima_alp", "adpcm_ima_ssi", "adpcm_ima_ws", "adpcm_swf",
    "adpcm_ms", "adpcm_yamaha", "adpcm_argo"
};

static int refuse_buffer;

static int get_buffer(AVCodecContext *ctx, AVPacket *pkt, int flags)
{
    if (refuse_buffer) {
        refuse_buffer = 0;
        return AVERROR(ENOMEM);
    }
    int ret = avcodec_default_get_encode_buffer(ctx, pkt, flags);
    if (ret >= 0)
        memset(pkt->data, 0xa5, pkt->size);
    return ret;
}

static void hex(const uint8_t *data, int size)
{
    for (int i = 0; i < size; i++)
        printf("%02x", data[i]);
}

static void fill(AVFrame *frame, int block, int trellis)
{
    int planar = av_sample_fmt_is_planar(frame->format);
    int channels = frame->ch_layout.nb_channels;
    uint32_t x = 1099;
    for (int i = 0; i < frame->nb_samples; i++) {
        for (int lane = 0; lane < channels; lane++) {
            x = x * 1664525 + 1013904223;
            int16_t *samples = (int16_t *)frame->extended_data[planar ? lane : 0];
            int sample;
            switch (block) {
            case 0: sample = i * 97 + lane * 11003 - 4100; break;
            case 1: sample = (i / 37 + lane) & 1 ? 32767 : -32768; break;
            case 2: sample = (int)(x >> 16) - 32768; break;
            default: sample = (i % 11 - 5) * (lane + 1); break;
            }
            /* FFmpeg's uint32 trellis cost can eliminate its entire frontier
             * on successive full-scale discontinuities. */
            samples[planar ? i : i * channels + lane] =
                trellis ? (int16_t)sample / 2 : (int16_t)sample;
        }
    }
}

static int exercise(int mode, int channels, int trellis, int block, int inject)
{
    const AVCodec *codec = avcodec_find_encoder_by_name(names[mode]);
    if (!codec)
        return 1;
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVFrame *frame = av_frame_alloc();
    AVPacket *pkt = av_packet_alloc();
    const enum AVSampleFormat *fmts;
    int ret = avcodec_get_supported_config(ctx, codec, AV_CODEC_CONFIG_SAMPLE_FORMAT,
                                          0, (const void **)&fmts, NULL);
    if (ret < 0)
        return 2;
    ctx->sample_fmt = fmts[0];
    ctx->sample_rate = 22050;
    ctx->time_base = (AVRational){1, 22050};
    ctx->trellis = trellis;
    ctx->get_encode_buffer = get_buffer;
    av_channel_layout_default(&ctx->ch_layout, channels);
    if (codec->priv_class && block)
        av_opt_set_int(ctx->priv_data, "block_size", block, 0);
    ret = avcodec_open2(ctx, codec, NULL);
    printf("open %s %d %d %d %d %d", names[mode], channels, trellis, block, inject, ret);
    if (ret < 0) {
        putchar('\n');
        goto done;
    }
    printf(" %d %d %d ", ctx->frame_size, ctx->block_align, ctx->bits_per_coded_sample);
    hex(ctx->extradata, ctx->extradata_size);
    putchar('\n');
    /* The stock ALP encoder accepts trellis at open and aborts on a frame. */
    if (mode == 4 && trellis)
        goto done;
    int emitted = 0;
    for (int k = 0; k < 5; k++) {
        frame->format = ctx->sample_fmt;
        frame->sample_rate = ctx->sample_rate;
        frame->nb_samples = ctx->frame_size;
        if (k == 4 && (codec->capabilities & AV_CODEC_CAP_SMALL_LAST_FRAME))
            frame->nb_samples = 7;
        frame->pts = (int64_t)k * ctx->frame_size;
        if (av_channel_layout_copy(&frame->ch_layout, &ctx->ch_layout) < 0 ||
            av_frame_get_buffer(frame, 0) < 0)
            return 3;
        fill(frame, k, trellis);
        refuse_buffer = inject && k == 2;
        ret = avcodec_send_frame(ctx, frame);
        printf("frame %d %d %d\n", k, frame->nb_samples, ret);
        av_frame_unref(frame);
        while ((ret = avcodec_receive_packet(ctx, pkt)) >= 0) {
            printf("packet %d %" PRId64 " %" PRId64 " %d ", pkt->size,
                   pkt->pts, pkt->duration, pkt->flags);
            hex(pkt->data, pkt->size);
            putchar('\n');
            emitted++;
            av_packet_unref(pkt);
        }
        printf("receive %d\n", ret);
    }
    ret = avcodec_send_frame(ctx, NULL);
    printf("flush %d %d\n", ret, avcodec_receive_packet(ctx, pkt));
    if (emitted < (inject ? 4 : 5))
        return 4;
done:
    avcodec_free_context(&ctx);
    av_packet_free(&pkt);
    av_frame_free(&frame);
    return 0;
}

/* Stock dereferences a null tree root on this right channel. A rejected
 * multichannel packet must also leave the successfully searched left lane
 * at its prior state, so the next packet matches a fresh encoder. */
static int empty_frontier(void)
{
    const AVCodec *codec = avcodec_find_encoder_by_name("adpcm_swf");
    AVPacket *packets[2] = {av_packet_alloc(), av_packet_alloc()};
    for (int attempt = 0; attempt < 2; attempt++) {
        AVCodecContext *ctx = avcodec_alloc_context3(codec);
        AVFrame *f = av_frame_alloc();
        ctx->sample_fmt = AV_SAMPLE_FMT_S16;
        ctx->sample_rate = 22050;
        ctx->time_base = (AVRational){1, 22050};
        ctx->trellis = 1;
        av_channel_layout_default(&ctx->ch_layout, 2);
        if (avcodec_open2(ctx, codec, NULL) < 0) return 1;
        f->format = ctx->sample_fmt;
        f->sample_rate = ctx->sample_rate;
        f->nb_samples = ctx->frame_size;
        av_channel_layout_default(&f->ch_layout, 2);
        if (av_frame_get_buffer(f, 0) < 0) return 2;
        if (!attempt) {
            fill(f, 0, 1);
            int16_t *samples = (int16_t *)f->data[0];
            samples[1] = -32768;
            samples[3] = -24000;
            samples[5] = 32767;
            int ret = avcodec_send_frame(ctx, f);
            if (ret >= 0) ret = avcodec_receive_packet(ctx, packets[0]);
            if (ret != AVERROR_INVALIDDATA) return 3;
            if (av_frame_make_writable(f) < 0) return 4;
        }
        fill(f, 2, 1);
        if (avcodec_send_frame(ctx, f) < 0 || avcodec_receive_packet(ctx, packets[attempt]) < 0)
            return 5;
        avcodec_free_context(&ctx);
        av_frame_free(&f);
    }
    int match = packets[0]->size == packets[1]->size &&
                !memcmp(packets[0]->data, packets[1]->data, packets[0]->size);
    av_packet_free(&packets[0]);
    av_packet_free(&packets[1]);
    return match ? 0 : 6;
}

int main(int argc, char **argv)
{
    av_log_set_level(AV_LOG_QUIET);
    if (argc == 2 && !strcmp(argv[1], "--empty-frontier"))
        return empty_frontier();
    for (int mode = 0; mode < sizeof(names) / sizeof(*names); mode++) {
        for (int channels = 1; channels <= 3; channels++) {
            for (int i = 0; i < 3; i++) {
                int ret = exercise(mode, channels, (int[]){0, 1, 5}[i], 512, i == 0);
                if (ret) return ret;
            }
        }
        if (exercise(mode, 1, 17, 512, 0))
            return 5;
        if (mode == 0 || mode == 2 || mode == 8 || mode == 9) {
            if (exercise(mode, 1, 0, 33, 0) ||
                exercise(mode, 1, 1, 33, 0))
                return 6;
        }
    }
    return ferror(stdout) != 0;
}
