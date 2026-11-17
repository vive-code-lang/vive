/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavformat/avformat.h"
#include "libavutil/log.h"

static int in_header;

static void trace(void *ctx, int level, const char *fmt, va_list args)
{
    if (ctx || level != AV_LOG_DEBUG)
        return;
    if (!strcmp(fmt, "layer%d, %d Hz, %d kbits/s, "))
        in_header = 1;
    if (in_header) {
        vprintf(fmt, args);
        if (!strcmp(fmt, "\n")) in_header = 0;
    }
}

static int frames(AVCodecContext *dec, AVFrame *frame, AVPacket *pkt)
{
    int rc = avcodec_send_packet(dec, pkt);
    if (rc < 0) return rc;
    while ((rc = avcodec_receive_frame(dec, frame)) >= 0) {
        printf("frame %d %"PRId64" %d\n", frame->nb_samples, frame->pts, frame->format);
        av_frame_unref(frame);
    }
    return rc == AVERROR(EAGAIN) || rc == AVERROR_EOF ? 0 : rc;
}

int main(int argc, char **argv)
{
    AVFormatContext *src = NULL, *dst = NULL;
    const AVCodec *codec;
    AVCodecContext *dec = NULL;
    AVPacket *pkt = av_packet_alloc();
    AVFrame *frame = av_frame_alloc();
    AVStream *stream, *output;
    int index, rc;
    if (argc != 3 || !pkt || !frame) return 2;
    av_log_set_level(AV_LOG_DEBUG);
    av_log_set_callback(trace);
    if ((rc = avformat_open_input(&src, argv[1], NULL, NULL)) < 0 ||
        (rc = avformat_find_stream_info(src, NULL)) < 0 ||
        (rc = av_find_best_stream(src, AVMEDIA_TYPE_AUDIO, -1, -1, &codec, 0)) < 0) goto done;
    index = rc;
    stream = src->streams[index];
    dec = avcodec_alloc_context3(codec);
    if (!dec) { rc = AVERROR(ENOMEM); goto done; }
    if ((rc = avcodec_parameters_to_context(dec, stream->codecpar)) < 0) goto done;
    dec->thread_count = 1;
    if ((rc = avcodec_open2(dec, codec, NULL)) < 0 ||
        (rc = avformat_alloc_output_context2(&dst, NULL, "mp3", argv[2])) < 0) goto done;
    output = avformat_new_stream(dst, NULL);
    if (!output) { rc = AVERROR(ENOMEM); goto done; }
    output->time_base = stream->time_base;
    dst->flags |= AVFMT_FLAG_BITEXACT;
    if ((rc = avcodec_parameters_copy(output->codecpar, stream->codecpar)) < 0 ||
        (rc = avio_open(&dst->pb, argv[2], AVIO_FLAG_WRITE)) < 0 ||
        (rc = avformat_write_header(dst, NULL)) < 0) goto done;
    while ((rc = av_read_frame(src, pkt)) >= 0) {
        if (pkt->stream_index == index) {
            printf("packet %d %"PRId64"\n", pkt->size, pkt->pts);
            if ((rc = frames(dec, frame, pkt)) < 0) goto done;
            av_packet_rescale_ts(pkt, stream->time_base, output->time_base);
            pkt->stream_index = output->index;
            if ((rc = av_interleaved_write_frame(dst, pkt)) < 0) goto done;
        }
        av_packet_unref(pkt);
    }
    if (rc == AVERROR_EOF && (rc = frames(dec, frame, NULL)) >= 0)
        rc = av_write_trailer(dst);
done:
    if (dst) avio_closep(&dst->pb);
    avformat_free_context(dst);
    avcodec_free_context(&dec);
    av_frame_free(&frame);
    av_packet_free(&pkt);
    avformat_close_input(&src);
    return rc < 0;
}
