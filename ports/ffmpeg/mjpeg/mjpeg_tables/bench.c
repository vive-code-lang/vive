/* Decode original demuxed packets in fresh decoder contexts. */
#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include "libavcodec/avcodec.h"
#include "libavformat/avformat.h"
#include "libavutil/imgutils.h"
#include "libavutil/mem.h"

static uint64_t cpu_ns(void)
{
    struct timespec t;
    clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &t);
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

static void receive(AVCodecContext *ctx, AVFrame *frame, uint64_t *frames, uint64_t *bytes)
{
    int rc;
    while ((rc = avcodec_receive_frame(ctx, frame)) >= 0) {
        int size = av_image_get_buffer_size(frame->format, frame->width, frame->height, 1);
        assert(size > 0);
        *bytes += size;
        ++*frames;
        av_frame_unref(frame);
    }
    assert(rc == AVERROR_EOF || rc == AVERROR(EAGAIN));
}

int main(int argc, char **argv)
{
    assert(argc == 3);
    unsigned repeats = atoi(argv[2]);
    AVFormatContext *in = NULL;
    assert(avformat_open_input(&in, argv[1], NULL, NULL) == 0);
    assert(avformat_find_stream_info(in, NULL) >= 0);
    const AVCodec *codec;
    int stream = av_find_best_stream(in, AVMEDIA_TYPE_VIDEO, -1, -1, &codec, 0);
    assert(stream >= 0);
    AVCodecParameters *par = avcodec_parameters_alloc();
    assert(avcodec_parameters_copy(par, in->streams[stream]->codecpar) == 0);
    AVPacket *pkt = av_packet_alloc(), **packets = NULL;
    int count = 0, rc;
    while ((rc = av_read_frame(in, pkt)) >= 0) {
        if (pkt->stream_index == stream) {
            packets = av_realloc_array(packets, count+1, sizeof(*packets));
            assert(packets && (packets[count++] = av_packet_clone(pkt)));
        }
        av_packet_unref(pkt);
    }
    assert(rc == AVERROR_EOF && count);
    av_packet_free(&pkt);
    avformat_close_input(&in);

    uint64_t frames = 0, bytes = 0, start = cpu_ns();
    for (unsigned i = 0; i < repeats; i++) {
        AVCodecContext *ctx = avcodec_alloc_context3(codec);
        AVFrame *frame = av_frame_alloc();
        assert(frame && ctx && avcodec_parameters_to_context(ctx, par) >= 0);
        ctx->thread_count = 1;
        ctx->idct_algo = FF_IDCT_SIMPLE;
        ctx->flags |= AV_CODEC_FLAG_BITEXACT;
        assert(avcodec_open2(ctx, codec, NULL) == 0);
        for (int k = 0; k < count; k++) {
            assert(avcodec_send_packet(ctx, packets[k]) == 0);
            receive(ctx, frame, &frames, &bytes);
        }
        assert(avcodec_send_packet(ctx, NULL) == 0);
        receive(ctx, frame, &frames, &bytes);
        av_frame_free(&frame);
        avcodec_free_context(&ctx);
    }
    uint64_t elapsed = cpu_ns() - start;
    printf("%"PRIu64" %d %u %"PRIu64" %"PRIu64"\n", elapsed, count, repeats, frames, bytes);
    for (int k = 0; k < count; k++)
        av_packet_free(&packets[k]);
    av_free(packets);
    avcodec_parameters_free(&par);
}
