/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Public decode API: seek before the reorder queue drains, reuse the same
 * frame-threaded decoder, then flush after a complete drain and play again. */
#include <stdio.h>
#include "libavcodec/avcodec.h"
#include "libavformat/avformat.h"
#include "libavutil/adler32.h"
#include "libavutil/imgutils.h"
#include "libavutil/video_enc_params.h"

static int read_frames(AVCodecContext *decoder, AVFrame *frame, unsigned *frames)
{
    int ret;
    while ((ret = avcodec_receive_frame(decoder, frame)) >= 0) {
        int bytes = av_image_get_buffer_size(frame->format, frame->width, frame->height, 1);
        if (bytes < 0)
            return bytes;
        uint8_t *data = av_malloc(bytes);
        if (!data)
            return AVERROR(ENOMEM);
        ret = av_image_copy_to_buffer(data, bytes, (const uint8_t * const *)frame->data,
                                      frame->linesize, frame->format, frame->width, frame->height, 1);
        if (ret >= 0) {
            printf("%"PRId64" %d %d %d %d %d %u", frame->pts, frame->width, frame->height,
                   frame->format, frame->flags, frame->decode_error_flags, av_adler32_update(1, data, bytes));
            AVFrameSideData *sd = av_frame_get_side_data(frame, AV_FRAME_DATA_VIDEO_ENC_PARAMS);
            if (sd) {
                AVVideoEncParams *v = (AVVideoEncParams *)sd->data;
                printf(" qp:%d,%d,%d,%u", v->qp, v->delta_qp[1][0], v->delta_qp[2][0], v->nb_blocks);
                /* Stock's frame-threaded maps vary between identical runs.
                 * The single-thread replay observes every macroblock. */
                if (decoder->thread_count == 1) {
                    for (unsigned i = 0; i < v->nb_blocks; i++) {
                        const AVVideoBlockParams *b = av_video_enc_params_block(v, i);
                        printf(" %d", b->delta_qp);
                    }
                }
            }
            putchar('\n');
            (*frames)++;
        }
        av_free(data);
        av_frame_unref(frame);
        if (ret < 0)
            return ret;
    }
    return ret == AVERROR(EAGAIN) || ret == AVERROR_EOF ? 0 : ret;
}

int main(int argc, char **argv)
{
    AVFormatContext *input = NULL;
    AVCodecContext *ctx = NULL;
    AVFrame *frame = av_frame_alloc();
    AVPacket **packets = NULL, *packet = av_packet_alloc();
    unsigned count = 0;
    if (argc != 3 || !frame || !packet || avformat_open_input(&input, argv[1], NULL, NULL) < 0 ||
        avformat_find_stream_info(input, NULL) < 0)
        return 1;
    int stream = av_find_best_stream(input, AVMEDIA_TYPE_VIDEO, -1, -1, NULL, 0);
    const AVCodec *codec = avcodec_find_decoder(AV_CODEC_ID_H264);
    if (stream < 0 || !(ctx = avcodec_alloc_context3(codec)) ||
        avcodec_parameters_to_context(ctx, input->streams[stream]->codecpar) < 0)
        return 1;
    ctx->thread_count = atoi(argv[2]); ctx->thread_type = FF_THREAD_FRAME;
    ctx->export_side_data |= AV_CODEC_EXPORT_DATA_VIDEO_ENC_PARAMS | AV_CODEC_EXPORT_DATA_FILM_GRAIN;
    if (avcodec_open2(ctx, codec, NULL) < 0)
        return 1;
    while (av_read_frame(input, packet) >= 0) {
        if (packet->stream_index == stream) {
            packet->dts = packet->pts = 1001 * (int64_t)count;
            packets = av_realloc_array(packets, count + 1, sizeof(*packets));
            if (!packets || !(packets[count] = av_packet_clone(packet)))
                return 1;
            count++;
        }
        av_packet_unref(packet);
    }
    if (count < 4)
        return 1;
    for (unsigned epoch = 0; epoch < 3; epoch++) {
        if (epoch)
            avcodec_flush_buffers(ctx);
        unsigned n = epoch ? count : count / 2;
        unsigned frames = 0;
        printf("epoch %u: %u packets\n", epoch, n);
        for (unsigned i = 0; i < n; i++)
            if (avcodec_send_packet(ctx, packets[i]) < 0 || read_frames(ctx, frame, &frames) < 0)
                return 1;
        if (epoch && (avcodec_send_packet(ctx, NULL) < 0 || read_frames(ctx, frame, &frames) < 0))
            return 1;
        printf("%u frames\n", frames);
        if (!frames)
            return 1;
    }
    for (unsigned i = 0; i < count; i++)
        av_packet_free(&packets[i]);
    av_free(packets);
    avcodec_free_context(&ctx); av_frame_free(&frame); av_packet_free(&packet);
    avformat_close_input(&input);
    return 0;
}
