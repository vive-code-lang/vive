/* Exercise both installed libavcodec registrations on complete, deterministic YUV422 frames. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <libavcodec/avcodec.h>
#include <libavutil/error.h>
#include <libavutil/intreadwrite.h>
#include <libavutil/opt.h>

static void check(int result)
{
    if (result < 0) {
        char error[AV_ERROR_MAX_STRING_SIZE];
        av_strerror(result, error, sizeof(error));
        fprintf(stderr, "%s\n", error);
        exit(1);
    }
}

int main(int argc, char **argv)
{
    if (argc != 4) return 2;
    int height = atoi(argv[1]), width = 256;
    FILE *packets = fopen(argv[2], "wb"), *planes = fopen(argv[3], "wb");
    if (!packets || !planes) return 2;
    const AVCodec *encoder = avcodec_find_encoder_by_name("dnxhd");
    const AVCodec *decoder = avcodec_find_decoder(AV_CODEC_ID_DNXHD);
    if (!encoder || !decoder) return 1;
    AVCodecContext *enc = avcodec_alloc_context3(encoder), *dec = avcodec_alloc_context3(decoder);
    enc->width = width;
    enc->height = height;
    enc->pix_fmt = AV_PIX_FMT_YUV422P;
    enc->time_base = (AVRational){1, 25};
    enc->flags |= AV_CODEC_FLAG_BITEXACT;
    dec->flags |= AV_CODEC_FLAG_BITEXACT;
    enc->thread_count = dec->thread_count = 1;
    check(av_opt_set(enc->priv_data, "profile", "dnxhr_lb", 0));
    check(avcodec_open2(enc, encoder, NULL));
    check(avcodec_open2(dec, decoder, NULL));
    AVFrame *src = av_frame_alloc(), *frame = av_frame_alloc();
    AVPacket *pkt = av_packet_alloc();
    src->width = width;
    src->height = height;
    src->format = enc->pix_fmt;
    check(av_frame_get_buffer(src, 32));
    for (int k = 0; k < 2; k++) {
        check(av_frame_make_writable(src));
        src->pts = k;
        for (int p = 0; p < 3; p++) {
            for (int y = 0; y < height; y++) {
                uint8_t *row = src->data[p] + y * src->linesize[p];
                for (int x = 0; x < (p ? width / 2 : width); x++)
                    row[x] = (x * (p+2) + y * 3 + k * 37) & 255;
            }
        }
        check(avcodec_send_frame(enc, src));
        check(avcodec_receive_packet(enc, pkt));
        if (fwrite(pkt->data, 1, pkt->size, packets) != (size_t)pkt->size) return 1;
        printf("%d %lld %d %u %u ", k, (long long)pkt->pts, pkt->size,
               (unsigned)AV_RB16(pkt->data + 2), (unsigned)AV_RB32(pkt->data + 40));
        check(avcodec_send_packet(dec, pkt));
        check(avcodec_receive_frame(dec, frame));
        if (frame->width != width || frame->height != height || frame->format != AV_PIX_FMT_YUV422P) return 1;
        for (int p = 0; p < 3; p++) {
            size_t bytes = p ? width / 2 : width;
            for (int y = 0; y < height; y++)
                if (fwrite(frame->data[p] + y * frame->linesize[p], 1, bytes, planes) != bytes) return 1;
        }
        av_frame_unref(frame);
        av_packet_unref(pkt);
        if (avcodec_receive_packet(enc, pkt) != AVERROR(EAGAIN)) return 1;
        if (avcodec_receive_frame(dec, frame) != AVERROR(EAGAIN)) return 1;
        puts("again");
    }
    check(avcodec_send_frame(enc, NULL));
    check(avcodec_send_packet(dec, NULL));
    if (avcodec_receive_packet(enc, pkt) != AVERROR_EOF || avcodec_receive_frame(dec, frame) != AVERROR_EOF) return 1;
    puts("eof");
    av_packet_free(&pkt);
    av_frame_free(&src);
    av_frame_free(&frame);
    avcodec_free_context(&enc);
    avcodec_free_context(&dec);
    return fclose(packets) || fclose(planes);
}
