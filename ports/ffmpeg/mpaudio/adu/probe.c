/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Record real registered callbacks and public send/receive results, including PCM planes. */
#include <assert.h>
#include <fenv.h>
#include <inttypes.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/codec_internal.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/cpu.h"

static void message(void *ctx, int level, const char *format, va_list args)
{
    if (level <= AV_LOG_ERROR)
        vfprintf(stderr, format, args);
}

static int allocate(AVCodecContext *ctx, AVFrame *frame, int flags)
{
    int *deny = ctx->opaque;
    if (*deny) {
        *deny = 0;
        return AVERROR(ENOMEM);
    }
    return avcodec_default_get_buffer2(ctx, frame, flags);
}

static void record(const AVFrame *frame, FILE *pcm)
{
    int ch = frame->ch_layout.nb_channels, width = av_get_bytes_per_sample(frame->format);
    int planar = av_sample_fmt_is_planar(frame->format), planes = planar ? ch : 1;
    int bytes = frame->nb_samples * width * (planar ? 1 : ch);
    printf("frame %d %d %d %d %d %" PRIu64 "\n", frame->nb_samples, ch, width,
           planar, frame->sample_rate, frame->ch_layout.u.mask);
    for (int i = 0; i < planes; ++i)
        assert(fwrite(frame->extended_data[i], 1, bytes, pcm) == bytes);
}

int main(int argc, char **argv)
{
    assert(argc == 8 || argc == 9);
    const AVCodec *codec = avcodec_find_decoder_by_name(argv[1]);
    assert(codec);
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVFrame *frame = av_frame_alloc();
    AVPacket *pkt = av_packet_alloc();
    unsigned char wire[4];
    int direct = atoi(argv[2]), deny = 0, rc;
    FILE *packets = fopen(argv[6], "rb"), *pcm = fopen(argv[7], "wb");
    assert(ctx && frame && pkt && packets && pcm);
    av_log_set_callback(message);
    const char *rounding = getenv("VIVE_MPA_TEST_ROUND");
    if (rounding) {
        const int modes[] = { FE_TONEAREST, FE_TOWARDZERO, FE_UPWARD, FE_DOWNWARD };
        assert(fesetround(modes[atoi(rounding)]) == 0);
    }
    if (getenv("VIVE_MPA_TEST_SCALAR"))
        av_force_cpu_flags(0);
    if (getenv("VIVE_MPA_TEST_BITEXACT"))
        ctx->flags |= AV_CODEC_FLAG_BITEXACT;
    ctx->sample_rate = atoi(argv[3]);
    ctx->opaque = &deny;
    ctx->get_buffer2 = allocate;
    ctx->thread_count = 1;
    if (atoi(argv[4]))
        ctx->request_sample_fmt = strstr(codec->name, "float") ? AV_SAMPLE_FMT_FLT : AV_SAMPLE_FMT_S16;
    ctx->extradata_size = strlen(argv[5]) / 2;
    if (ctx->extradata_size) {
        ctx->extradata = av_mallocz(ctx->extradata_size + AV_INPUT_BUFFER_PADDING_SIZE);
        for (int i = 0; i < ctx->extradata_size; ++i) {
            unsigned v;
            assert(sscanf(argv[5] + 2*i, "%2x", &v) == 1);
            ctx->extradata[i] = v;
        }
    }
    if (argc == 9)
        av_max_alloc(strtoul(argv[8], NULL, 10));
    rc = avcodec_open2(ctx, codec, NULL);
    printf("open %d %d %d %" PRIu64 "\n", rc, ctx->sample_rate, ctx->ch_layout.nb_channels,
           ctx->ch_layout.u.mask);
    while (rc >= 0 && fread(wire, 1, sizeof(wire), packets) == sizeof(wire)) {
        uint32_t size = AV_RL32(wire);
        if (size == UINT32_MAX) {
            avcodec_flush_buffers(ctx);
            puts("flush");
            continue;
        }
        if (size == UINT32_MAX - 1) {
            deny = 1;
            continue;
        }
        assert(av_new_packet(pkt, size) == 0 && fread(pkt->data, 1, size, packets) == size);
        pkt->pts = pkt->dts = ftell(packets);
        int got = 0, status;
        if (direct) {
            status = ffcodec(codec)->cb.decode(ctx, frame, &got, pkt);
        } else {
            status = avcodec_send_packet(ctx, pkt);
            if (status >= 0) {
                status = avcodec_receive_frame(ctx, frame);
                got = status >= 0;
            }
        }
        printf("packet %d %d %d %" PRId64 " %d\n", status, got, ctx->sample_rate,
               ctx->bit_rate, ctx->ch_layout.nb_channels);
        if (got)
            record(frame, pcm);
        av_frame_unref(frame);
        av_packet_unref(pkt);
    }
    av_packet_free(&pkt);
    av_frame_free(&frame);
    avcodec_free_context(&ctx);
    if (rounding)
        printf("fenv %d %d\n", fegetround(), fetestexcept(FE_ALL_EXCEPT));
    assert(!ferror(packets) && !ferror(pcm));
    fclose(packets);
    fclose(pcm);
    return 0;
}
