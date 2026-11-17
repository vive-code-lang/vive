/* Public VP8/VP9 decoder output. Each frame carries its own dimensions. */
#include <stdio.h>
#include "libavcodec/avcodec.h"
#include "libavformat/avformat.h"
#include "libavutil/imgutils.h"
#include "libavutil/pixdesc.h"

static int receive(AVCodecContext *decoder, AVFrame *frame)
{
    int rc;
    while ((rc = avcodec_receive_frame(decoder, frame)) == 0) {
        int n = av_image_get_buffer_size(frame->format, frame->width, frame->height, 1);
        if (n < 0) return n;
        uint8_t *pixels = av_malloc(n);
        if (!pixels) return AVERROR(ENOMEM);
        rc = av_image_copy_to_buffer(pixels, n, (const uint8_t * const *)frame->data,
                                     frame->linesize, frame->format, frame->width, frame->height, 1);
        if (rc >= 0) {
            printf("%dx%d %s %d %d %d %d\n", frame->width, frame->height, av_get_pix_fmt_name(frame->format),
                   decoder->profile, frame->colorspace, frame->color_range, n);
            fwrite(pixels, 1, n, stdout);
        }
        av_free(pixels);
        av_frame_unref(frame);
        if (rc < 0) return rc;
    }
    return rc == AVERROR(EAGAIN) || rc == AVERROR_EOF ? 0 : rc;
}

int main(int argc, char **argv)
{
    if (argc != 3) return 2;
    const AVCodec *codec = avcodec_find_decoder_by_name(argv[1]);
    AVFormatContext *format = NULL;
    AVCodecContext *decoder = avcodec_alloc_context3(codec);
    AVPacket *packet = av_packet_alloc();
    AVFrame *frame = av_frame_alloc();
    av_log_set_level(AV_LOG_QUIET);
    int rc = avformat_open_input(&format, argv[2], NULL, NULL);
    if (rc < 0) goto end;
    rc = avformat_find_stream_info(format, NULL);
    if (rc < 0) goto end;
    int stream = av_find_best_stream(format, AVMEDIA_TYPE_VIDEO, -1, -1, NULL, 0);
    if (stream < 0) { rc = stream; goto end; }
    rc = avcodec_parameters_to_context(decoder, format->streams[stream]->codecpar);
    if (rc < 0) goto end;
    decoder->thread_count = 1;
    rc = avcodec_open2(decoder, codec, NULL);
    if (rc < 0) goto end;
    while ((rc = av_read_frame(format, packet)) >= 0) {
        if (packet->stream_index == stream) {
            rc = avcodec_send_packet(decoder, packet);
            if (rc >= 0) rc = receive(decoder, frame);
        }
        av_packet_unref(packet);
        if (rc < 0) goto end;
    }
    if (rc == AVERROR_EOF) {
        rc = avcodec_send_packet(decoder, NULL);
        if (rc >= 0) rc = receive(decoder, frame);
    }
end:
    printf("end %d\n", rc);
    av_frame_free(&frame); av_packet_free(&packet);
    avcodec_free_context(&decoder); avformat_close_input(&format);
    return rc < 0;
}
