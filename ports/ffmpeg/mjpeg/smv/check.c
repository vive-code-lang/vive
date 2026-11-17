/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/adler32.h"
#include "libavutil/avassert.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"

static unsigned frames, retained, waits, refusals;

static unsigned checksum(const AVFrame *frame)
{
    unsigned digest = 1;
    for (int y = frame->crop_top; y < frame->height - (int)frame->crop_bottom; y++)
        digest = av_adler32_update(digest, frame->data[0] + (ptrdiff_t)y * frame->linesize[0], frame->width);
    return digest;
}

static void drain(AVCodecContext *ctx, AVFrame **saved)
{
    AVFrame *frame = av_frame_alloc();
    int ret;
    while ((ret = avcodec_receive_frame(ctx, frame)) == 0) {
        printf("frame %d %d %zu %zu %"PRId64" %"PRId64" %"PRId64" %u\n", frame->width, frame->height,
               frame->crop_top, frame->crop_bottom, frame->pts, frame->pkt_dts, frame->duration, checksum(frame));
        if (!*saved) *saved = av_frame_clone(frame);
        frames++;
        av_frame_unref(frame);
    }
    printf("receive %d\n", ret);
    waits += ret == AVERROR(EAGAIN);
    refusals += ret != AVERROR(EAGAIN) && ret != AVERROR_EOF;
    av_frame_free(&frame);
}

static void sequence(const uint8_t *jpeg, size_t size, unsigned count, unsigned trial)
{
    AVFrame *saved = NULL;
    const AVCodec *codec = avcodec_find_decoder(AV_CODEC_ID_SMVJPEG);
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    ctx->apply_cropping = trial & 1;
    ctx->thread_count = 1;
    ctx->extradata = av_mallocz(4 + AV_INPUT_BUFFER_PADDING_SIZE);
    ctx->extradata_size = 4;
    AV_WL32(ctx->extradata, count);
    av_assert0(avcodec_open2(ctx, codec, NULL) == 0);
    drain(ctx, &saved);
    for (int i = 0; i < 5; i++) {
        AVPacket *pkt = av_packet_alloc();
        int corrupt = i == 2;
        av_assert0(av_new_packet(pkt, corrupt ? 4 : size) == 0);
        if (corrupt)
            memset(pkt->data, 0, pkt->size);
        else
            memcpy(pkt->data, jpeg, size);
        pkt->pts = i == 1 ? AV_NOPTS_VALUE : i * 617 - 963;
        pkt->dts = i * 89 - 102;
        pkt->duration = trial == 2 ? -17 - i : i * 73 + 19;
        int ret = avcodec_send_packet(ctx, pkt);
        printf("send %u %u %d %d\n", count, trial, i, ret);
        refusals += ret < 0;
        av_packet_free(&pkt);
        if (ret >= 0) drain(ctx, &saved);
        if (i == 3) avcodec_flush_buffers(ctx);
    }
    printf("eof %d\n", avcodec_send_packet(ctx, NULL));
    drain(ctx, &saved);
    avcodec_free_context(&ctx);
    if (saved) {
        printf("retained %u\n", checksum(saved));
        retained++;
    }
    av_frame_free(&saved);
}

int main(int argc, char **argv)
{
    const unsigned counts[] = {1, 2, 3, 5, 7, 11};
    av_log_set_level(AV_LOG_QUIET);
    for (int i = 1; i < argc; i++) {
        FILE *input = fopen(argv[i], "rb");
        av_assert0(input && fseek(input, 0, SEEK_END) == 0);
        size_t size = ftell(input);
        uint8_t *jpeg = av_malloc(size);
        rewind(input);
        av_assert0(fread(jpeg, 1, size, input) == size);
        fclose(input);
        for (unsigned c = 0; c < sizeof(counts)/sizeof(*counts); c++)
            for (unsigned t = 0; t < 3; t++) sequence(jpeg, size, counts[c], t);
        av_free(jpeg);
    }
    av_assert0(frames && retained && waits && refusals);
    fprintf(stderr, "%u subframes, %u retained frames, %u EAGAIN, %u rejected packets\n",
            frames, retained, waits, refusals);
    return 0;
}
