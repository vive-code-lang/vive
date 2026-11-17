/* Exercise the two real AVCodec registrations and their caller-owned frames. */
#include <fenv.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/channel_layout.h"
#include "libavutil/cpu.h"
#include "libavutil/opt.h"
#include "libavcodec/avcodec.h"
#include "libavcodec/audio_frame_queue.h"
#include "libavcodec/encode.h"
#include "libavcodec/lpc.h"

int mlpe_test_packet(AVCodecContext *, AVPacket *, int64_t);
int mlpe_test_queue(AudioFrameQueue *, const AVFrame *);
int mlpe_test_lpc(LPCContext *, int, int, enum FFLPCType);

static int fault;
int mlpe_test_packet(AVCodecContext *ctx, AVPacket *pkt, int64_t size)
{
    return fault == 1 ? AVERROR(ENOMEM) : ff_alloc_packet(ctx, pkt, size);
}
int mlpe_test_queue(AudioFrameQueue *queue, const AVFrame *frame)
{
    return fault == 2 ? AVERROR(ENOMEM) : ff_af_queue_add(queue, frame);
}
int mlpe_test_lpc(LPCContext *ctx, int size, int order, enum FFLPCType kind)
{
    return fault == 3 || fault == 4 ? AVERROR(ENOMEM) : ff_lpc_init(ctx, size, order, kind);
}

static uint32_t sample(unsigned frame, unsigned i, unsigned ch, int wide)
{
    uint32_t v = i + frame * 149u;
    v = (v * (v + 2911u) + (i >> 2) * ch + (ch + 7) * 428u) * 46271u;
    return wide ? v & 0xffffff00u : v & 0xffffu;
}

static void record(const char *kind, int64_t a, int64_t b, int64_t c, int64_t d)
{
    fprintf(stdout, "%s %" PRId64 " %" PRId64 " %" PRId64 " %" PRId64 "\n", kind, a, b, c, d);
}

static int receive(AVCodecContext *ctx, AVPacket *pkt, AVPacket *held, unsigned *np)
{
    int ret;
    while ((ret = avcodec_receive_packet(ctx, pkt)) >= 0) {
        record("packet", pkt->pts, pkt->dts, pkt->duration, pkt->flags);
        record("bytes", pkt->size, 0, 0, 0);
        if (fwrite(pkt->data, 1, pkt->size, stdout) != (size_t)pkt->size) return 2;
        if (!(*np)++ && av_packet_ref(held, pkt) < 0) return 3;
        av_packet_unref(pkt);
    }
    return ret;
}

int main(int argc, char **argv)
{
    if (argc != 8) return 2;
    const AVCodec *codec = avcodec_find_encoder_by_name(argv[1]);
    if (!codec) return 3;
    int profile = atoi(argv[2]), cpu = atoi(argv[3]), rounding = atoi(argv[4]);
    unsigned total = atoi(argv[5]), tail = atoi(argv[6]);
    int inject = atoi(argv[7]);
    static const int directions[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
    if (fesetround(directions[rounding])) return 4;
    if (cpu == 0) av_force_cpu_flags(0);
    else if (cpu == 1) av_force_cpu_flags(-1);
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVPacket *pkt = av_packet_alloc(), *held = av_packet_alloc();
    AVFrame *f = av_frame_alloc();
    if (!ctx || !pkt || !held || !f) return 5;
    ctx->sample_rate = profile == 1 ? 96000 : profile == 5 ? 25000 : 48000;
    ctx->sample_fmt = profile == 1 || profile == 2 ? AV_SAMPLE_FMT_S32P :
                      profile == 6 ? AV_SAMPLE_FMT_FLTP : AV_SAMPLE_FMT_S16P;
    int wide = ctx->sample_fmt == AV_SAMPLE_FMT_S32P;
    uint64_t mask = profile == 2 ? (!strcmp(argv[1],"mlp") ? 0x3f : 0x60f) :
                    profile == 3 ? 0x107 : profile == 7 ? 0x1ff : 0x3;
    av_channel_layout_from_mask(&ctx->ch_layout, mask);
    ctx->time_base = (AVRational){1, ctx->sample_rate};
    ctx->strict_std_compliance = FF_COMPLIANCE_EXPERIMENTAL;
    ctx->flags |= AV_CODEC_FLAG_BITEXACT;
    if (profile == 1 || profile == 2) {
        if (av_opt_set(ctx->priv_data, "lpc_type", "cholesky", 0) < 0 ||
            av_opt_set_int(ctx->priv_data, "lpc_passes", profile, 0) < 0) return 6;
    }
    if (av_opt_set_int(ctx->priv_data, "max_interval", 8, 0) < 0) return 7;
    fault = inject == 3 ? 3 : 0;
    int ret = avcodec_open2(ctx, codec, NULL);
    record("open", ret, ctx->frame_size, ctx->bits_per_raw_sample, ctx->delay);
    if (ret < 0) goto done;
    fault = inject;
    if (profile >= 5) return 8;
    ret = avcodec_receive_packet(ctx, pkt);
    if (ret != AVERROR(EAGAIN)) return 9;
    unsigned np = 0;
    for (unsigned j = 0; j < total; ++j) {
        unsigned n = j + 1 == total && tail ? tail : ctx->frame_size;
        f->format = ctx->sample_fmt;
        f->sample_rate = ctx->sample_rate;
        if (av_channel_layout_copy(&f->ch_layout, &ctx->ch_layout) < 0) return 10;
        f->nb_samples = n;
        f->pts = 197 + (int64_t)j * ctx->frame_size;
        if (av_frame_get_buffer(f, 0) < 0) return 11;
        for (int ch = 0; ch < f->ch_layout.nb_channels; ++ch) {
            for (unsigned i = 0; i < n; ++i) {
                uint32_t v = sample(j,i,ch,wide);
                if (wide) ((uint32_t *)f->extended_data[ch])[i] = v;
                else ((uint16_t *)f->extended_data[ch])[i] = v;
            }
        }
        ret = avcodec_send_frame(ctx, f);
        record("send", j, ret, n, 0);
        for (int ch = 0; ch < f->ch_layout.nb_channels; ++ch)
            for (unsigned i = 0; i < n; ++i) {
                uint32_t v = wide ? ((uint32_t *)f->extended_data[ch])[i] :
                                    ((uint16_t *)f->extended_data[ch])[i];
                if (v != sample(j,i,ch,wide)) return 12;
            }
        av_frame_unref(f);
        if (ret < 0) break;
        ret = receive(ctx, pkt, held, &np);
        if (ret != AVERROR(EAGAIN)) break;
    }
    if (inject) {
        record("injected", ret, 0, 0, 0);
        if (ret != AVERROR(ENOMEM)) return 13;
        goto done;
    }
    if (ret != AVERROR(EAGAIN) && total) return 14;
    ret = avcodec_send_frame(ctx, NULL);
    if (ret < 0) return 15;
    ret = receive(ctx, pkt, held, &np);
    if (ret != AVERROR_EOF) return 16;
    if (avcodec_receive_packet(ctx, pkt) != AVERROR_EOF || avcodec_send_frame(ctx, NULL) != AVERROR_EOF) return 17;
    record("drained", ret, np, 0, 0);
    if (total && !np) return 18;
    if (held->size) {
        avcodec_free_context(&ctx);
        record("held", held->pts, held->duration, held->size, held->flags);
        if (fwrite(held->data, 1, held->size, stdout) != (size_t)held->size) return 19;
    }
done:
    av_frame_free(&f);
    av_packet_free(&pkt);
    av_packet_free(&held);
    avcodec_free_context(&ctx);
    return 0;
}
