/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Generate source packets with the H.263 encoder's real macroblock side data. */
#include "libavutil/opt.h"

static int encode_sample(enum AVCodecID id)
{
    const AVCodec *codec = avcodec_find_encoder(id);
    AVCodecContext *c = avcodec_alloc_context3(codec);
    AVFrame *f = av_frame_alloc();
    AVPacket *p = av_packet_alloc();
    c->width = 176;
    c->height = 144;
    c->time_base = (AVRational){ 1, 25 };
    c->pix_fmt = AV_PIX_FMT_YUV420P;
    c->gop_size = 12;
    if (id == AV_CODEC_ID_H263 && av_opt_set_int(c->priv_data, "mb_info", 37, 0) < 0)
        return 1;
    if (avcodec_open2(c, codec, NULL) < 0)
        return 1;
    f->width = c->width;
    f->height = c->height;
    f->format = c->pix_fmt;
    if (av_frame_get_buffer(f, 32) < 0)
        return 1;
    for (unsigned t = 0; t <= 6; t++) {
        if (t < 6) {
            if (av_frame_make_writable(f) < 0)
                return 1;
            for (unsigned plane = 0; plane < 3; plane++) {
                int w = c->width >> !!plane, h = c->height >> !!plane;
                for (int y = 0; y < h; y++)
                    for (int x = 0; x < w; x++)
                        f->data[plane][y * f->linesize[plane] + x] =
                            ((x + 3 * t) * 7) ^ ((y + t) * 11) ^ (plane * 53);
            }
            f->pts = t;
        }
        if (avcodec_send_frame(c, t < 6 ? f : NULL) < 0)
            return 1;
        int ret;
        while ((ret = avcodec_receive_packet(c, p)) == 0) {
            size_t n = 0;
            const uint8_t *info = av_packet_get_side_data(p, AV_PKT_DATA_H263_MB_INFO, &n);
            uint8_t head[8];
            AV_WB32(head, p->size);
            AV_WB32(head + 4, n);
            if (fwrite(head, 1, 8, stdout) != 8 || fwrite(p->data, 1, p->size, stdout) != p->size ||
                (n && fwrite(info, 1, n, stdout) != n))
                return 1;
            av_packet_unref(p);
        }
        if (ret != AVERROR(EAGAIN) && ret != AVERROR_EOF)
            return 1;
    }
    av_frame_free(&f);
    av_packet_free(&p);
    avcodec_free_context(&c);
    return ferror(stdout);
}
