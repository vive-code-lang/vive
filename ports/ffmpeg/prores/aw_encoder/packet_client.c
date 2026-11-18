/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Read native planar samples from stdin. Write length-prefixed encoder packets
 * to stdout and the visible samples returned by the stock decoder to a file. */
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/common.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/opt.h"
#include "libavutil/pixdesc.h"

static void diagnostic(void *context, int level, const char *fmt, va_list args)
{
    char message[512];
    vsnprintf(message, sizeof(message), fmt, args);
    if (level <= AV_LOG_ERROR || strstr(message, " profile") || strstr(message, " encoding") ||
        strstr(message, "color primaries") || strstr(message, "color trc") || strstr(message, "colorspace"))
        fprintf(stderr, "log %d %s", level, message);
}

static int plane_width(const AVFrame *frame, int plane)
{
    int sub = (plane == 1 || plane == 2) ? av_pix_fmt_desc_get(frame->format)->log2_chroma_w : 0;
    return AV_CEIL_RSHIFT(frame->width, sub);
}

static AVFrame *read_frame(AVCodecContext *codec, int index, int field, int layout)
{
    AVFrame *f = av_frame_alloc();
    f->width = codec->width;
    f->height = codec->height;
    f->format = codec->pix_fmt;
    f->pts = index;
    if (field == 1 || field == 2) f->flags |= AV_FRAME_FLAG_INTERLACED;
    if (field == 1) f->flags |= AV_FRAME_FLAG_TOP_FIELD_FIRST;
    f->color_primaries = index ? 200 : AVCOL_PRI_BT2020;
    f->color_trc = index ? 200 : AVCOL_TRC_SMPTE2084;
    f->colorspace = index ? 200 : AVCOL_SPC_BT2020_NCL;
    for (int p = 0; p < av_pix_fmt_count_planes(f->format); p++) {
        int bytes = 2 * plane_width(f, p);
        int stride = FFALIGN(bytes, 64) + (layout == 2 && p == 2 ? 64 : 0);
        f->buf[p] = av_buffer_allocz((FFALIGN(f->height, 32) + 32) * stride + AV_INPUT_BUFFER_PADDING_SIZE);
        if (!f->buf[p]) return NULL;
        f->linesize[p] = layout == 1 ? -stride : stride;
        f->data[p] = f->buf[p]->data + (layout == 1 ? (f->height - 1) * stride : 0);
        for (int y = 0; y < f->height; y++)
            if (fread(f->data[p] + (ptrdiff_t)y * f->linesize[p], 1, bytes, stdin) != (size_t)bytes)
                return NULL;
    }
    return f;
}

int main(int argc, char **argv)
{
    if (argc != 10) return 1;
    const AVCodec *encoder = avcodec_find_encoder_by_name(argv[1]);
    const AVCodec *decoder = avcodec_find_decoder(AV_CODEC_ID_PRORES);
    if (!encoder || !decoder) return 1;
    AVCodecContext *c = avcodec_alloc_context3(encoder);
    AVCodecContext *d = avcodec_alloc_context3(decoder);
    AVPacket *packet = av_packet_alloc();
    AVFrame *image = av_frame_alloc();
    FILE *raw = fopen(argv[9], "wb");
    if (!c || !d || !packet || !image || !raw) return 1;
    c->profile = !strcmp(argv[2], "auto") ? AV_PROFILE_UNKNOWN : atoi(argv[2]);
    c->pix_fmt = av_get_pix_fmt(argv[3]);
    c->width = atoi(argv[4]); c->height = atoi(argv[5]);
    int field = atoi(argv[6]), layout = atoi(argv[7]);
    c->thread_count = d->thread_count = 1;
    c->time_base = (AVRational){1, 25};
    if (field) c->flags |= AV_CODEC_FLAG_INTERLACED_DCT;
    av_opt_set(c->priv_data, "vendor", argv[8], 0);
    av_log_set_callback(diagnostic);
    av_log_set_level(AV_LOG_DEBUG);
    int ret = avcodec_open2(c, encoder, NULL);
    fprintf(stderr, "open %d %d %u %d %d\n", ret, c->profile, c->codec_tag,
            c->bits_per_raw_sample, c->bits_per_coded_sample);
    if (ret >= 0) {
        d->codec_tag = c->codec_tag;
        if (avcodec_open2(d, decoder, NULL) < 0) return 1;
        for (int i = 0; i < 2; i++) {
            AVFrame *input = read_frame(c, i, field, layout);
            if (!input || avcodec_send_frame(c, input) < 0 || avcodec_receive_packet(c, packet) < 0)
                return 1;
            av_frame_free(&input);
            uint8_t length[4];
            AV_WB32(length, packet->size);
            fwrite(length, 1, 4, stdout);
            fwrite(packet->data, 1, packet->size, stdout);
            if (avcodec_send_packet(d, packet) < 0 || avcodec_receive_frame(d, image) < 0) return 1;
            fprintf(stderr, "frame %d %d %d %d %d %d %d\n", image->width, image->height, image->format,
                    image->flags, image->color_primaries, image->color_trc, image->colorspace);
            for (int p = 0; p < av_pix_fmt_count_planes(image->format); p++)
                for (int y = 0; y < image->height; y++)
                    fwrite(image->data[p] + (ptrdiff_t)y * image->linesize[p], 2, plane_width(image, p), raw);
            av_frame_unref(image);
            av_packet_unref(packet);
        }
        ret = avcodec_send_frame(c, NULL);
        fprintf(stderr, "flush %d %d\n", ret, avcodec_receive_packet(c, packet));
    }
    av_packet_free(&packet);
    av_frame_free(&image);
    avcodec_free_context(&d);
    avcodec_free_context(&c);
    return fclose(raw) != 0 || ferror(stdout);
}
