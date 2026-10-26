/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "host.h"

#include <assert.h>
#include <limits.h>
#include <stdio.h>
#include <libavcodec/avcodec.h>
#include <libavformat/avformat.h>
#include <libavutil/mem.h>

static int extent(int n, int plane) { return plane ? (n + 1) / 2 : n; }

static void compare(const AVFrame *held, const AVFrame *current, bool flipped)
{
    assert(held->width == current->width && held->height == current->height);
    assert(held->pts == current->pts && held->best_effort_timestamp == current->best_effort_timestamp);
    for (int p = 0; p < 3; ++p) {
        int w = extent(held->width, p), h = extent(held->height, p);
        assert((held->data[p] == current->data[p]) == !flipped);
        assert((av_frame_get_plane_buffer(held, p)->buffer == av_frame_get_plane_buffer(current, p)->buffer) == !flipped);
        for (int y = 0; y < h; ++y) {
            const uint8_t *old = held->data[p] + (ptrdiff_t)y * held->linesize[p];
            const uint8_t *now = current->data[p] + (ptrdiff_t)y * current->linesize[p];
            for (int x = 0; x < w; ++x) assert(now[x] == old[flipped ? w-1-x : x]);
        }
    }
}

static void flip_decoded(AVFrame *frame, FILE *raw, int index)
{
    assert(frame->format == AV_PIX_FMT_YUV420P);
    AVFrame *held = av_frame_clone(frame);
    assert(held && !av_frame_is_writable(frame));
    if (index == 3) {
        /* The shell fits under the real libavutil allocation limit. Its
           picture backing cannot fit. Restore the limit before decoding on. */
        av_max_alloc(2048);
        AVFrame *probe = av_frame_alloc();
        assert(probe);
        probe->format = frame->format;
        probe->width = frame->width;
        probe->height = frame->height;
        assert(av_frame_get_buffer(probe, 0) == AVERROR(ENOMEM));
        av_frame_free(&probe);
        assert(vr_hflip_picture(frame) == AVERROR(ENOMEM));
        av_max_alloc(INT_MAX);
        compare(held, frame, false);
    }
    assert(vr_hflip_picture(frame) == 0);
    compare(held, frame, true);
    for (int p = 0; p < 3; ++p)
        for (int y = 0; y < extent(held->height, p); ++y)
            for (int x = 0; x < extent(held->width, p); ++x)
                assert(fgetc(raw) == held->data[p][(ptrdiff_t)y * held->linesize[p] + x]);
    av_frame_free(&held);
}

static void test_negative_stride(void)
{
    AVFrame *f = av_frame_alloc();
    assert(f);
    f->format = AV_PIX_FMT_YUV420P;
    f->width = 97;
    f->height = 65;
    assert(av_frame_get_buffer(f, 32) == 0);
    for (int p = 0; p < 3; ++p) {
        int rows = extent(f->height, p);
        f->data[p] += (ptrdiff_t)(rows-1) * f->linesize[p];
        f->linesize[p] = -f->linesize[p];
        for (int y = 0; y < rows; ++y)
            for (int x = 0; x < extent(f->width, p); ++x)
                f->data[p][(ptrdiff_t)y * f->linesize[p] + x] = (uint8_t)(19*p + 3*y + 7*x);
    }
    AVFrame *held = av_frame_clone(f);
    assert(held && vr_hflip_picture(f) == 0);
    compare(held, f, true);
    av_frame_free(&held);
    av_frame_free(&f);
}

static int drain(AVCodecContext *dec, AVFrame *f, FILE *raw, int *count)
{
    int rc;
    while ((rc = avcodec_receive_frame(dec, f)) == 0) {
        flip_decoded(f, raw, (*count)++);
        av_frame_unref(f);
    }
    return rc;
}

int main(int argc, char **argv)
{
    assert(argc == 3);
    FILE *raw = fopen(argv[2], "rb");
    AVFormatContext *input = NULL;
    assert(raw && avformat_open_input(&input, argv[1], NULL, NULL) == 0);
    assert(avformat_find_stream_info(input, NULL) >= 0);
    const AVCodec *codec;
    int video = av_find_best_stream(input, AVMEDIA_TYPE_VIDEO, -1, -1, &codec, 0);
    assert(video >= 0);
    AVCodecContext *dec = avcodec_alloc_context3(codec);
    assert(dec && avcodec_parameters_to_context(dec, input->streams[video]->codecpar) == 0);
    dec->thread_count = 1;
    assert(avcodec_open2(dec, codec, NULL) == 0);
    AVPacket *pkt = av_packet_alloc();
    AVFrame *f = av_frame_alloc();
    assert(pkt && f);
    int count = 0, rc;
    while ((rc = av_read_frame(input, pkt)) >= 0) {
        if (pkt->stream_index == video) {
            assert(avcodec_send_packet(dec, pkt) == 0);
            assert(drain(dec, f, raw, &count) == AVERROR(EAGAIN));
        }
        av_packet_unref(pkt);
    }
    assert(rc == AVERROR_EOF && avcodec_send_packet(dec, NULL) == 0);
    int before_flush = count;
    assert(drain(dec, f, raw, &count) == AVERROR_EOF);
    assert(count == 29 && count > before_flush && fgetc(raw) == EOF);
    test_negative_stride();
    printf("{\"pictures\":%d,\"after_refusal\":%d,\"delayed\":%d,\"negative_stride\":true}\n",
           count, count-4, count-before_flush);
    av_frame_free(&f);
    av_packet_free(&pkt);
    avcodec_free_context(&dec);
    avformat_close_input(&input);
    fclose(raw);
    return 0;
}
