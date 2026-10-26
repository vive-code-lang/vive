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
#include <libavutil/opt.h>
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
    if (getenv("VIVE_FLAC_ENCODE_SHORT_PACKET"))
        pkt->size = 1;
    size_t extent = (size_t)pkt->size + AV_INPUT_BUFFER_PADDING_SIZE + 32;
    pkt->buf = av_buffer_alloc(extent);
    if (!pkt->buf)
        return AVERROR(ENOMEM);
    pkt->data = pkt->buf->data;
    memset(pkt->data, 0xa5, extent);
    if (ctx->opaque) {
        AVBufferRef **guard = ctx->opaque;
        *guard = av_buffer_ref(pkt->buf);
        assert(*guard);
    }
    return 0;
}

static int deny_packet(AVCodecContext *ctx, AVPacket *pkt, int flags)
{
    fputs("host packet allocation denied\n", stderr);
    return AVERROR(ENOMEM);
}

/* The instrumented flacenc.o links this in place of av_fast_malloc. */
void flac_test_scratch_alloc(void *ptr, unsigned *size, size_t minimum)
{
    if (getenv("VIVE_FLAC_ENCODE_DENY_SCRATCH")) {
        av_freep(ptr);
        *size = 0;
        fputs("FLAC scratch allocation denied\n", stderr);
    } else {
        av_fast_malloc(ptr, size, minimum);
    }
}

int main(int argc, char **argv)
{
    /* Packed little-endian PCM, channels, sample rate, frame size, cycles, output, optional depth. */
    assert(argc == 7 || argc == 8);
    int ch = atoi(argv[2]), rate = atoi(argv[3]), block = atoi(argv[4]), cycles = atoi(argv[5]);
    int bits = argc == 8 ? atoi(argv[7]) : 16;
    const char *layouts[] = { "mono", "stereo", "3.0", "quad", "5.0(side)", "5.1(side)", "6.1", "7.1" };
    AVBufferRef *guard = NULL;
    assert((bits == 16 || bits == 24 || bits == 32) && ch >= 1 && ch <= 8);
    FILE *pcm = fopen(argv[1], "rb");
    assert(pcm);
    fseek(pcm, 0, SEEK_END);
    long bytes = ftell(pcm);
    rewind(pcm);
    int width = bits / 8;
    assert(bytes > 0 && bytes % (width * ch) == 0 && cycles > 0 && block >= 16);
    size_t total = (size_t)bytes / (width * ch), count = (total + block - 1) / block;
    const AVCodec *encoder = avcodec_find_encoder(AV_CODEC_ID_FLAC);
    AVCodecContext *ctx = avcodec_alloc_context3(encoder);
    assert(encoder && ctx);
    ctx->sample_fmt = bits == 16 ? AV_SAMPLE_FMT_S16 : AV_SAMPLE_FMT_S32;
    ctx->bits_per_raw_sample = bits;
    if (bits == 32)
        ctx->strict_std_compliance = FF_COMPLIANCE_EXPERIMENTAL;
    ctx->sample_rate = rate;
    ctx->frame_size = block;
    ctx->time_base = (AVRational){1, rate};
    ctx->thread_count = 1;
    assert(av_channel_layout_from_string(&ctx->ch_layout, layouts[ch-1]) == 0);
    if (getenv("VIVE_FLAC_ENCODE_ASSIGNMENT"))
        assert(av_opt_set(ctx->priv_data, "ch_mode", getenv("VIVE_FLAC_ENCODE_ASSIGNMENT"), 0) == 0);
    if (getenv("VIVE_FLAC_ENCODE_CHECK_UNTOUCHED"))
        ctx->opaque = &guard;
    if (getenv("VIVE_FLAC_ENCODE_DENY_HOST"))
        ctx->get_encode_buffer = deny_packet;
    else if (strcmp(argv[6], "-") || ctx->opaque)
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
            uint8_t raw[4];
            assert(fread(raw, 1, width, pcm) == (size_t)width);
            if (bits == 16)
                AV_WN16(f->data[0] + 2 * i, AV_RL16(raw));
            else if (bits == 24)
                AV_WN32(f->data[0] + 4 * i, ((uint32_t)AV_RL24(raw) << 8) | (i & 255));
            else
                AV_WN32(f->data[0] + 4 * i, AV_RL32(raw));
        }
        if (getenv("VIVE_FLAC_ENCODE_SHORT_FRAME"))
            f->buf[0]->size = (size_t)f->nb_samples * ch * av_get_bytes_per_sample(f->format) - 1;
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
    int warm = getenv("VIVE_FLAC_ENCODE_PROFILE") != NULL;
    int ret = 0;
    for (int pass = -warm; ret >= 0 && pass < cycles; ++pass) {
        if (pass == 0 && warm) {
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
            if (getenv("VIVE_FLAC_ENCODE_TRACE"))
                fprintf(stderr, "packet %" PRId64 " %" PRId64 " %d\n", pkt->pts, pkt->duration, pkt->size);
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
    uint64_t elapsed = warm ? now_ns() - start : 0;
    uint64_t last_cycles = warm ? cpu_cycles() : 0;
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
    if (guard) {
        assert(av_buffer_get_ref_count(guard) == 1);
        size_t capacity = guard->size - AV_INPUT_BUFFER_PADDING_SIZE - 32;
        for (size_t i = 0; i < capacity; ++i)
            assert(guard->data[i] == 0xa5);
        for (size_t i = guard->size - 32; i < guard->size; ++i)
            assert(guard->data[i] == 0xa5);
        av_buffer_unref(&guard);
        fputs("packet unchanged and released\n", stderr);
    }
    return ret < 0 ? 23 : 0;
}
