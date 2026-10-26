/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _POSIX_C_SOURCE 200809L
#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <libavcodec/avcodec.h>
#include <libavutil/buffer.h>

static int padded_frame(AVCodecContext *ctx, AVFrame *frame, int flags)
{
    size_t stride = ((2 * (size_t)frame->nb_samples + 63) / 32) * 32;
    frame->linesize[0] = (int)stride;
    for (int ch = 0; ch < ctx->ch_layout.nb_channels; ++ch) {
        frame->buf[ch] = av_buffer_alloc(stride);
        if (!frame->buf[ch])
            return AVERROR(ENOMEM);
        frame->data[ch] = frame->buf[ch]->data;
        memset(frame->data[ch], 0xa5, stride);
    }
    frame->extended_data = frame->data;
    return 0;
}

static uint64_t nanoseconds(void)
{
    struct timespec now;
    clock_gettime(CLOCK_MONOTONIC, &now);
    return (uint64_t)now.tv_sec * UINT64_C(1000000000) + now.tv_nsec;
}

int main(int argc, char **argv)
{
    /* Args: compressed block file, block size, channels, cycles, PCM output or '-'. */
    assert(argc == 6);
    int align = atoi(argv[2]), channels = atoi(argv[3]), cycles = atoi(argv[4]);
    int samples = 1 + 8 * (align / (4 * channels) - 1);
    FILE *src = fopen(argv[1], "rb");
    assert(src);
    fseek(src, 0, SEEK_END);
    long size = ftell(src);
    rewind(src);
    assert(size > 0 && size % align == 0);
    size_t block_count = (size_t)size / align;
    /* Correctness packets contain two blocks to exercise decoder consumption.
       The timed API sends one packet per block, as recorded in the receipt. */
    size_t batch = strcmp(argv[5], "-") ? 2 : 1;
    size_t count = (block_count + batch - 1) / batch;
    AVPacket **packets = calloc(count, sizeof(*packets));
    assert(packets);
    for (size_t i = 0; i < count; ++i) {
        size_t remaining = block_count - i * batch;
        int bytes = align * (int)(remaining < batch ? remaining : batch);
        packets[i] = av_packet_alloc();
        assert(packets[i] && av_new_packet(packets[i], bytes) == 0);
        assert(fread(packets[i]->data, 1, bytes, src) == (size_t)bytes);
    }
    fclose(src);
    FILE *pcm = strcmp(argv[5], "-") ? fopen(argv[5], "wb") : NULL;
    assert(!strcmp(argv[5], "-") || pcm);
    const AVCodec *codec = avcodec_find_decoder(AV_CODEC_ID_ADPCM_IMA_WAV);
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVFrame *frame = av_frame_alloc();
    assert(codec && ctx && frame);
    ctx->sample_rate = 16000;
    ctx->bits_per_coded_sample = 4;
    ctx->block_align = align;
    ctx->thread_count = 1;
    av_channel_layout_default(&ctx->ch_layout, channels);
    if (pcm)
        ctx->get_buffer2 = padded_frame;
    assert(avcodec_open2(ctx, codec, NULL) == 0);
    uint64_t digest = 0, frames = 0, start = nanoseconds();
    for (int cycle = 0; cycle < cycles; ++cycle) {
        for (size_t i = 0; i < count; ++i) {
            assert(avcodec_send_packet(ctx, packets[i]) == 0);
            for (int part = 0; part < packets[i]->size / align; ++part) {
                assert(avcodec_receive_frame(ctx, frame) == 0);
                assert(frame->format == AV_SAMPLE_FMT_S16P && frame->nb_samples == samples);
                assert(frame->ch_layout.nb_channels == channels && frame->linesize[0] >= 2 * samples);
                for (int ch = 0; ch < channels; ++ch) {
                    const int16_t *data = (const int16_t *)frame->extended_data[ch];
                    digest += (uint16_t)data[0] + (uint16_t)data[samples - 1];
                    if (pcm) {
                        assert(frame->extended_data[ch] == frame->buf[ch]->data);
                        for (int k = 2 * samples; k < frame->linesize[0]; ++k)
                            assert(frame->extended_data[ch][k] == 0xa5);
                    }
                }
                if (pcm) {
                    for (int n = 0; n < samples; ++n) {
                        for (int ch = 0; ch < channels; ++ch) {
                            uint16_t v = (uint16_t)((int16_t *)frame->extended_data[ch])[n];
                            fputc(v & 255, pcm);
                            fputc(v >> 8, pcm);
                        }
                    }
                }
                ++frames;
                av_frame_unref(frame);
            }
        }
    }
    uint64_t elapsed = nanoseconds() - start;
    if (pcm)
        fclose(pcm);
    printf("%" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", elapsed, frames, frames * samples, digest);
    av_frame_free(&frame);
    avcodec_free_context(&ctx);
    for (size_t i = 0; i < count; ++i)
        av_packet_free(&packets[i]);
    free(packets);
    return 0;
}
