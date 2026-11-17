/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _POSIX_C_SOURCE 200809L
#include <assert.h>
#include <inttypes.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <libavcodec/avcodec.h>
#include <libavutil/cpu.h>
#include <libavutil/intreadwrite.h>
#include <libavutil/log.h>
#include <libavutil/opt.h>

#ifndef STOCK_PADDING
#define STOCK_PADDING 0
#endif

static int guarded_buffer(AVCodecContext *ctx, AVFrame *frame, int flags)
{
    if (getenv("VIVE_FLAC_DENY_HOST")) {
        fputs("host allocation denied\n", stderr);
        return AVERROR(ENOMEM);
    }
    int channels = frame->ch_layout.nb_channels;
    int planes = av_sample_fmt_is_planar(frame->format) ? channels : 1;
    int width = av_get_bytes_per_sample(frame->format);
    int bytes = width * frame->nb_samples * channels / planes;
    /* Stock SIMD may write the default aligned payload; guard beyond it. */
    int payload = STOCK_PADDING
        ? av_samples_get_buffer_size(NULL, channels, frame->nb_samples, frame->format, 0) / planes
        : (bytes + 31) & ~31;
    int stride = payload + 32;
    frame->linesize[0] = stride;
    for (int plane = 0; plane < planes; ++plane) {
        frame->buf[plane] = av_buffer_alloc(stride);
        if (!frame->buf[plane])
            return AVERROR(ENOMEM);
        frame->data[plane] = frame->buf[plane]->data;
        memset(frame->data[plane], 0xa5, stride);
        if (ctx->opaque) {
            AVBufferRef **guards = ctx->opaque;
            guards[plane] = av_buffer_ref(frame->buf[plane]);
            assert(guards[plane]);
        }
    }
    frame->extended_data = frame->data;
    return 0;
}

static size_t packet_batch(FILE *src, AVPacket ***list)
{
    size_t count = 0;
    uint8_t len[4];
    while (fread(len, 1, 4, src) == 4) {
        int size = AV_RL32(len);
        AVPacket *packet = av_packet_alloc();
        assert(size > 0 && packet && av_new_packet(packet, size) == 0);
        assert(fread(packet->data, 1, size, src) == size);
        *list = realloc(*list, (count + 1) * sizeof(**list));
        assert(*list);
        (*list)[count++] = packet;
    }
    assert(feof(src) && count);
    return count;
}

static uint32_t sample(const AVFrame *frame, int index, int ch)
{
    int planar = av_sample_fmt_is_planar(frame->format);
    int width = av_get_bytes_per_sample(frame->format);
    const uint8_t *p = frame->extended_data[planar ? ch : 0] +
        width * (size_t)(planar ? index : index * frame->ch_layout.nb_channels + ch);
    return width == 2 ? AV_RN16(p) : AV_RN32(p);
}

static void write_pcm(const AVFrame *frame, FILE *file)
{
    int channels = frame->ch_layout.nb_channels;
    int planes = av_sample_fmt_is_planar(frame->format) ? channels : 1;
    int width = av_get_bytes_per_sample(frame->format);
    int logical = frame->nb_samples * width * channels / planes;
    for (int p = 0; p < planes; ++p) {
        assert(frame->extended_data[p] == frame->buf[p]->data && frame->linesize[0] > logical);
        for (int i = STOCK_PADDING ? frame->linesize[0] - 32 : logical; i < frame->linesize[0]; ++i)
            assert(frame->extended_data[p][i] == 0xa5);
    }
    for (int i = 0; i < frame->nb_samples; ++i) {
        for (int ch = 0; ch < channels; ++ch) {
            uint32_t value = sample(frame, i, ch);
            for (int b = 0; b < width; ++b)
                fputc((value >> (8 * b)) & 255, file);
        }
    }
}

static uint64_t nanoseconds(void)
{
    struct timespec now;
    clock_gettime(CLOCK_MONOTONIC, &now);
    return (uint64_t)now.tv_sec * UINT64_C(1000000000) + now.tv_nsec;
}

int main(int argc, char **argv)
{
    /* Length-framed AVPackets, raw STREAMINFO or '-', requested layout, repeats, PCM output or '-'. */
    assert(argc == 6);
    if (getenv("VIVE_FLAC_TRACE_LOG")) {
        av_log_set_level(AV_LOG_DEBUG);
        av_log_set_flags(AV_LOG_PRINT_LEVEL);
    }
    const char *cpu_flags = getenv("VIVE_FLAC_CPU_FLAGS");
    if (cpu_flags) {
        unsigned flags = 0;
        assert(av_parse_cpu_caps(&flags, cpu_flags) >= 0);
        av_force_cpu_flags(flags & av_get_cpu_flags());
    }
    FILE *batch = fopen(argv[1], "rb");
    AVPacket **packets = NULL;
    assert(batch);
    size_t count = packet_batch(batch, &packets);
    fclose(batch);
    FILE *pcm = strcmp(argv[5], "-") ? fopen(argv[5], "wb") : NULL;
    assert(!strcmp(argv[5], "-") || pcm);
    const AVCodec *codec = avcodec_find_decoder(AV_CODEC_ID_FLAC);
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVFrame *frame = av_frame_alloc();
    assert(codec && ctx && frame);
    enum AVSampleFormat fmt = av_get_sample_fmt(argv[3]);
    assert(fmt != AV_SAMPLE_FMT_NONE);
    ctx->request_sample_fmt = fmt;
    ctx->thread_count = 1;
    AVChannelLayout layout = {0};
    const char *caller_layout = getenv("VIVE_FLAC_LAYOUT");
    if (caller_layout) {
        assert(av_channel_layout_from_string(&layout, caller_layout) == 0);
        assert(av_channel_layout_copy(&ctx->ch_layout, &layout) == 0);
    }
    AVBufferRef *guards[AV_NUM_DATA_POINTERS] = { 0 };
    if (getenv("VIVE_FLAC_CHECK_UNTOUCHED"))
        ctx->opaque = guards;
    if (pcm)
        ctx->get_buffer2 = guarded_buffer;
    const char *errors = getenv("VIVE_FLAC_ERRORS");
    if (errors)
        ctx->err_recognition = (int)strtol(errors, NULL, 0);
    if (getenv("VIVE_FLAC_OLD_LPC"))
        assert(av_opt_set_int(ctx->priv_data, "use_buggy_lpc", 1, 0) == 0);
    if (strcmp(argv[2], "-")) {
        FILE *info = fopen(argv[2], "rb");
        assert(info && fseek(info, 0, SEEK_END) == 0);
        long size = ftell(info);
        assert(size >= 0 && size <= INT_MAX && fseek(info, 0, SEEK_SET) == 0);
        ctx->extradata_size = (int)size;
        ctx->extradata = av_mallocz(size + AV_INPUT_BUFFER_PADDING_SIZE);
        assert(ctx->extradata && fread(ctx->extradata, 1, size, info) == (size_t)size);
        fclose(info);
    }
    int ret = avcodec_open2(ctx, codec, NULL);
    uint64_t frames = 0, samples = 0, digest = 0, start = pcm ? 0 : nanoseconds();
    for (int pass = 0; ret >= 0 && pass < atoi(argv[4]); ++pass) {
        for (size_t j = 0; ret >= 0 && j < count; ++j) {
            ret = avcodec_send_packet(ctx, packets[j]);
            while (ret >= 0 && (ret = avcodec_receive_frame(ctx, frame)) >= 0) {
                int n = frame->nb_samples, ch = frame->ch_layout.nb_channels;
                enum AVSampleFormat actual = ctx->bits_per_raw_sample > 16
                    ? (av_sample_fmt_is_planar(fmt) ? AV_SAMPLE_FMT_S32P : AV_SAMPLE_FMT_S32) : fmt;
                assert(frame->format == actual && n > 0 && ch > 0 && frame->sample_rate > 0);
                if (caller_layout && ch == layout.nb_channels) {
                    assert(frame->ch_layout.order == layout.order);
                    assert(av_channel_layout_compare(&frame->ch_layout, &layout) == 0);
                }
                if (getenv("VIVE_FLAC_TRACE_FRAMES")) {
                    assert(frame->ch_layout.order == AV_CHANNEL_ORDER_NATIVE);
                    fprintf(stderr, "frame %d %d %d %s %" PRIu64 "\n", n, ch, frame->sample_rate,
                            av_get_sample_fmt_name(frame->format), frame->ch_layout.u.mask);
                }
                for (int c = 0; c < ch; ++c)
                    digest += (uint64_t)sample(frame, 0, c) + sample(frame, n - 1, c);
                if (pcm)
                    write_pcm(frame, pcm);
                ++frames;
                samples += n;
                av_frame_unref(frame);
            }
            if (ret == AVERROR(EAGAIN))
                ret = 0;
        }
    }
    uint64_t elapsed = pcm ? 0 : nanoseconds() - start;
    if (ret < 0)
        fprintf(stderr, "AVCodec error %d %s; published %" PRIu64 " frames\n",
                ret, av_err2str(ret), frames);
    if (pcm)
        fclose(pcm);
    printf("%" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", elapsed, frames, samples, digest);
    av_frame_free(&frame);
    avcodec_free_context(&ctx);
    av_channel_layout_uninit(&layout);
    for (int p = 0; p < AV_NUM_DATA_POINTERS && guards[p]; ++p) {
        for (size_t i = 0; i < guards[p]->size; ++i)
            assert(guards[p]->data[i] == 0xa5);
        av_buffer_unref(&guards[p]);
        fputs("untouched plane\n", stderr);
    }
    for (size_t i = 0; i < count; ++i)
        av_packet_free(&packets[i]);
    free(packets);
    return ret < 0 ? 23 : 0;
}
