/* Observe horizontal bands, decoder status, and complete native-format pictures. */
#include <stdio.h>
#include "libavcodec/avcodec.h"
#include "libavformat/avformat.h"
#include "libavutil/imgutils.h"
#include "libavutil/log.h"

static void band(AVCodecContext *ctx, const AVFrame *f, int offsets[AV_NUM_DATA_POINTERS],
                 int y, int field, int height)
{
    printf("band %d %d %d %d %d %d\n", y, field, height, offsets[0], offsets[1], offsets[2]);
}

static void frames(AVCodecContext *ctx, AVFrame *f, FILE *pixels)
{
    int rc;
    while ((rc = avcodec_receive_frame(ctx, f)) == 0) {
        const int size = av_image_get_buffer_size(f->format, f->width, f->height, 1);
        uint8_t *data = av_malloc(size);
        if (!data) abort();
        int bytes = av_image_copy_to_buffer(data, size, (const uint8_t *const *)f->data,
                                            f->linesize, f->format, f->width, f->height, 1);
        if (bytes != size || fwrite(data, 1, size, pixels) != size) abort();
        printf("frame %d %d %d %d %d %d\n", f->width, f->height, f->format, f->flags,
               f->decode_error_flags, bytes);
        av_free(data);
        av_frame_unref(f);
    }
    printf("receive %d\n", rc);
}

int main(int argc, char **argv)
{
    if (argc != 4) return 2;
    AVFormatContext *fmt = NULL;
    const AVCodec *decoder = avcodec_find_decoder(AV_CODEC_ID_H264);
    AVCodecContext *ctx = avcodec_alloc_context3(decoder);
    AVPacket *pkt = av_packet_alloc();
    AVFrame *frame = av_frame_alloc();
    FILE *pixels = fopen(argv[2], "wb");
    if (!ctx || !pkt || !frame || !pixels) return 1;
    av_log_set_level(AV_LOG_ERROR);
    if (avformat_open_input(&fmt, argv[1], av_find_input_format("h264"), NULL) < 0 ||
        avformat_find_stream_info(fmt,NULL) < 0 || !fmt->nb_streams ||
        avcodec_parameters_to_context(ctx,fmt->streams[0]->codecpar) < 0) return 1;
    ctx->thread_count = 1;
    ctx->err_recognition = atoi(argv[3]);
    ctx->slice_flags |= SLICE_FLAG_ALLOW_FIELD;
    ctx->draw_horiz_band = band;
    if (avcodec_open2(ctx,decoder,NULL) < 0) return 1;
    while (av_read_frame(fmt,pkt) >= 0) {
        if (pkt->stream_index == 0) {
            int rc = avcodec_send_packet(ctx,pkt);
            printf("send %d %d\n",pkt->size,rc);
            frames(ctx,frame,pixels);
        }
        av_packet_unref(pkt);
    }
    int flush = avcodec_send_packet(ctx,NULL);
    printf("flush %d\n",flush);
    frames(ctx,frame,pixels);
    int closed = fclose(pixels);
    av_frame_free(&frame);
    av_packet_free(&pkt);
    avcodec_free_context(&ctx);
    avformat_close_input(&fmt);
    return !!closed;
}
