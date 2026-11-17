/* Drive the public encoder with signed input strides and retained frame references. */
#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/imgutils.h"
#include "libavutil/opt.h"
#include "libavutil/pixdesc.h"

static void drain(AVCodecContext *ctx, AVPacket *packet)
{
    int ret;
    while ((ret = avcodec_receive_packet(ctx, packet)) >= 0) {
        fprintf(stderr, "packet %"PRId64" %"PRId64" %"PRId64" %d %d\n", packet->pts,
                packet->dts, packet->duration, packet->flags, packet->size);
        assert(fwrite(packet->data, 1, packet->size, stdout) == (size_t)packet->size);
        av_packet_unref(packet);
    }
    fprintf(stderr, "receive %d\n", ret);
}

static void ranges(AVCodecContext *ctx, const AVCodec *codec)
{
    const void *out;
    int count;
    for (int strict = -2; strict <= 2; strict++) {
        ctx->strict_std_compliance = strict;
        assert(avcodec_get_supported_config(ctx, codec, AV_CODEC_CONFIG_COLOR_RANGE, 0, &out, &count) == 0);
        fprintf(stderr, "ranges %d %d", strict, count);
        for (int i = 0; i < count; i++) fprintf(stderr, " %d", ((const enum AVColorRange *)out)[i]);
        fputc('\n', stderr);
    }
}

int main(int argc, char **argv)
{
    assert(argc == 10);
    const AVCodec *codec = avcodec_find_encoder_by_name(argv[1]);
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVPacket *packet = av_packet_alloc();
    assert(codec && ctx && packet);
    av_log_set_level(AV_LOG_QUIET);
    ranges(ctx, codec);
    ctx->pix_fmt = av_get_pix_fmt(argv[2]);
    ctx->width = atoi(argv[3]);
    ctx->height = atoi(argv[4]);
    const int reverse = atoi(argv[5]), mode = atoi(argv[6]);
    ctx->thread_count = atoi(argv[7]);
    ctx->thread_type = FF_THREAD_SLICE;
    ctx->strict_std_compliance = atoi(argv[8]);
    ctx->trellis = atoi(argv[9]);
    ctx->color_range = AVCOL_RANGE_JPEG;
    ctx->time_base = (AVRational){1, 25};
    ctx->flags |= AV_CODEC_FLAG_BITEXACT;
    if (codec->id == AV_CODEC_ID_MJPEG)
        assert(av_opt_set_int(ctx->priv_data, "huffman", mode, 0) == 0);
    int ret = avcodec_open2(ctx, codec, NULL);
    fprintf(stderr, "open %d\n", ret);
    if (ret >= 0) {
        for (int frame = 0; frame < 3; frame++) {
            AVFrame *f = av_frame_alloc();
            f->width = ctx->width;
            f->height = ctx->height;
            f->format = ctx->pix_fmt;
            f->color_range = ctx->color_range;
            f->pts = 7 * frame + 3;
            assert(av_frame_get_buffer(f, 32) == 0);
            for (int k = 0; k < AV_NUM_DATA_POINTERS; k++)
                if (f->buf[k]) memset(f->buf[k]->data, 0x3d, f->buf[k]->size);
            const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(f->format);
            uint8_t *base[3];
            int stride[3];
            for (int i = 0; i < 3; i++) {
                int w = i ? AV_CEIL_RSHIFT(f->width, desc->log2_chroma_w) : f->width;
                int h = i ? AV_CEIL_RSHIFT(f->height, desc->log2_chroma_h) : f->height;
                if (reverse) {
                    f->data[i] += (h - 1) * f->linesize[i];
                    f->linesize[i] = -f->linesize[i];
                }
                base[i] = f->data[i];
                stride[i] = f->linesize[i];
                for (int y = 0; y < h; y++)
                    for (int x = 0; x < w; x++)
                        f->data[i][(ptrdiff_t)y * f->linesize[i] + x] =
                            13 * x + 29 * y + 7 * x * y + frame * 31 + i * 59;
            }
            AVFrame *retained = av_frame_clone(f);
            assert(retained);
            ret = avcodec_send_frame(ctx, f);
            fprintf(stderr, "send %d\n", ret);
            for (int i = 0; i < 3; i++)
                assert(f->data[i] == base[i] && f->linesize[i] == stride[i] &&
                       retained->data[i] == base[i] && retained->linesize[i] == stride[i]);
            av_frame_free(&f);
            av_frame_free(&retained);
            if (ret < 0) break;
            drain(ctx, packet);
        }
        ret = avcodec_send_frame(ctx, NULL);
        fprintf(stderr, "flush %d\n", ret);
        if (ret >= 0) drain(ctx, packet);
    }
    av_packet_free(&packet);
    avcodec_free_context(&ctx);
}
