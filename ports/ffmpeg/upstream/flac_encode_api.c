/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifdef __APPLE__
#define _DARWIN_C_SOURCE 1
#else
#define _POSIX_C_SOURCE 200809L
#endif
#include <assert.h>
#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <libavcodec/avcodec.h>
#include <libavutil/intreadwrite.h>
#ifdef __APPLE__
#include <libproc.h>
#include <sys/resource.h>
#include <unistd.h>
#endif

static uint64_t now_ns(void)
{
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + t.tv_nsec;
}

static uint64_t cpu_cycles(void)
{
#ifdef __APPLE__
    struct rusage_info_v4 info;
    if (proc_pid_rusage(getpid(), RUSAGE_INFO_V4, (rusage_info_t *)&info) == 0)
        return info.ri_cycles;
#endif
    return 0;
}

static int guarded_packet(AVCodecContext *ctx, AVPacket *pkt, int flags)
{
    size_t extent = (size_t)pkt->size + AV_INPUT_BUFFER_PADDING_SIZE + 32;
    pkt->buf = av_buffer_alloc(extent);
    if (!pkt->buf)
        return AVERROR(ENOMEM);
    pkt->data = pkt->buf->data;
    memset(pkt->data, 0xa5, extent);
    return 0;
}

static int deny_packet(AVCodecContext *ctx, AVPacket *pkt, int flags)
{
    fputs("host packet allocation denied\n", stderr);
    return AVERROR(ENOMEM);
}

int main(int argc, char **argv)
{
    /* Raw PCM, channels, sample rate, frame size, cycles, native FLAC file or '-'. */
    assert(argc == 7);
    int ch = atoi(argv[2]), rate = atoi(argv[3]), block = atoi(argv[4]), cycles = atoi(argv[5]);
    FILE *pcm = fopen(argv[1], "rb");
    assert(pcm);
    fseek(pcm, 0, SEEK_END);
    long bytes = ftell(pcm);
    rewind(pcm);
    assert(bytes > 0 && bytes % (2 * ch) == 0 && cycles > 0 && block >= 16);
    size_t total = (size_t)bytes / (2 * ch), count = (total + block - 1) / block;
    const AVCodec *encoder = avcodec_find_encoder(AV_CODEC_ID_FLAC);
    AVCodecContext *ctx = avcodec_alloc_context3(encoder);
    assert(encoder && ctx);
    ctx->sample_fmt = AV_SAMPLE_FMT_S16;
    ctx->sample_rate = rate;
    ctx->frame_size = block;
    ctx->time_base = (AVRational){1, rate};
    ctx->thread_count = 1;
    av_channel_layout_default(&ctx->ch_layout, ch);
    if (getenv("VIVE_FLAC_ENCODE_DENY_HOST"))
        ctx->get_encode_buffer = deny_packet;
    else if (strcmp(argv[6], "-"))
        ctx->get_encode_buffer = guarded_packet;
    assert(avcodec_open2(ctx, encoder, NULL) == 0);
    AVFrame **frames = calloc(count, sizeof(*frames));
    AVPacket *pkt = av_packet_alloc();
    assert(frames && pkt);
    for (size_t j = 0; j < count; ++j) {
        AVFrame *f = frames[j] = av_frame_alloc();
        assert(f);
        f->format = ctx->sample_fmt;
        f->nb_samples = (int)(total - j * block < block ? total - j * block : block);
        f->sample_rate = rate;
        assert(av_channel_layout_copy(&f->ch_layout, &ctx->ch_layout) == 0);
        assert(av_frame_get_buffer(f, 0) == 0);
        for (int i = 0; i < f->nb_samples * ch; ++i) {
            uint8_t pair[2];
            assert(fread(pair, 1, 2, pcm) == 2);
            AV_WN16(f->data[0] + 2 * i, AV_RL16(pair));
        }
    }
    fclose(pcm);
    FILE *flac = strcmp(argv[6], "-") ? fopen(argv[6], "wb") : NULL;
    assert(!strcmp(argv[6], "-") || flac);
    if (flac) {
        assert(ctx->extradata_size == 34);
        assert(fwrite("fLaC\x80\0\0\x22", 1, 8, flac) == 8);
        assert(fwrite(ctx->extradata, 1, 34, flac) == 34);
    }
    uint64_t packets = 0, payload = 0, samples = 0, all_samples = 0, digest = 0;
    uint64_t start = 0, first_cycles = 0;
    int warm = !flac && !getenv("VIVE_FLAC_ENCODE_PROBE") && !getenv("VIVE_FLAC_ENCODE_DENY_HOST");
    int ret = 0;
    for (int pass = -warm; ret >= 0 && pass < cycles; ++pass) {
        if (pass == 0) {
            first_cycles = cpu_cycles();
            start = now_ns();
        }
        for (size_t j = 0; ret >= 0 && j < count; ++j) {
            AVFrame *f = frames[j];
            f->pts = 123 + all_samples;
            ret = avcodec_send_frame(ctx, f);
            if (ret >= 0)
                ret = avcodec_receive_packet(ctx, pkt);
            if (ret < 0)
                break;
            assert(pkt->data && pkt->size > 0 && pkt->pts == f->pts && pkt->dts == f->pts);
            assert(pkt->duration == f->nb_samples);
            all_samples += f->nb_samples;
            if (pass >= 0) {
                ++packets;
                samples += f->nb_samples;
                payload += pkt->size;
                digest += AV_RB16(pkt->data+pkt->size-2);
            }
            if (flac) {
                for (size_t i = pkt->buf->size-32; i < pkt->buf->size; ++i)
                    assert(pkt->buf->data[i] == 0xa5);
                assert(fwrite(pkt->data, 1, pkt->size, flac) == pkt->size);
            }
            av_packet_unref(pkt);
        }
    }
    uint64_t elapsed = now_ns() - start;
    uint64_t last_cycles = cpu_cycles();
    uint64_t ticks = first_cycles && last_cycles >= first_cycles ? last_cycles - first_cycles : 0;
    if (ret >= 0) {
        assert(avcodec_send_frame(ctx, NULL) == 0);
        assert(avcodec_receive_packet(ctx, pkt) == 0 && pkt->size == 0);
        size_t info_size = 0;
        const uint8_t *info = av_packet_get_side_data(pkt, AV_PKT_DATA_NEW_EXTRADATA, &info_size);
        assert(info && info_size == 34 && pkt->pts == (int64_t)(123 + all_samples));
        assert((AV_RB64(info + 10) & UINT64_C(0xfffffffff)) == all_samples);
        if (flac) {
            assert(fseek(flac, 8, SEEK_SET) == 0 && fwrite(info, 1, 34, flac) == 34);
        }
        av_packet_unref(pkt);
        assert(avcodec_receive_packet(ctx, pkt) == AVERROR_EOF);
    } else {
        assert(pkt->size == 0 && !pkt->data);
        fprintf(stderr, "AVCodec error %d %s; published %" PRIu64 " packets\n", ret, av_err2str(ret), packets);
    }
    if (flac)
        fclose(flac);
    printf("%" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",
           elapsed, ticks, packets, samples, payload, digest);
    for (size_t j = 0; j < count; ++j)
        av_frame_free(&frames[j]);
    free(frames);
    av_packet_free(&pkt);
    avcodec_free_context(&ctx);
    return ret < 0 ? 23 : 0;
}
