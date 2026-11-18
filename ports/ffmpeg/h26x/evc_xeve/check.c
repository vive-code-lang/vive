/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavcodec/avcodec.h"
#include "libavutil/opt.h"

static int fail_allocation(AVCodecContext *c, AVPacket *out, int flags)
{
    int *after = c->opaque;
    return (*after)-- == 0 ? AVERROR(ENOMEM) : avcodec_default_get_encode_buffer(c, out, flags);
}

static int packets(AVCodecContext *c, AVPacket *p, FILE *stream)
{
    int ret;
    while ((ret = avcodec_receive_packet(c, p)) >= 0) {
        printf("packet %d %d %"PRId64" %"PRId64" %"PRId64" %d/%d %d\n",
               p->size, p->flags, p->pts, p->dts, p->duration, p->time_base.num, p->time_base.den, p->side_data_elems);
        for (int i = 0; i < p->side_data_elems; i++) {
            const AVPacketSideData *sd = &p->side_data[i];
            printf("side %d %zu ", sd->type, sd->size);
            for (size_t j = 0; j < sd->size; j++)
                printf("%02x", sd->data[j]);
            putchar('\n');
        }
        if (fwrite(p->data, 1, p->size, stream) != p->size)
            return AVERROR(EIO);
        av_packet_unref(p);
    }
    printf("receive %d\n", ret);
    return ret == AVERROR(EAGAIN) || ret == AVERROR_EOF ? 0 : ret;
}

static void pattern(AVFrame *f, int depth, unsigned tick)
{
    for (int plane = 0; plane < 3; plane++) {
        int w = plane ? (f->width + 1) / 2 : f->width;
        int h = plane ? (f->height + 1) / 2 : f->height;
        for (int y = 0; y < h; y++) {
            uint8_t *row = f->data[plane] + y * f->linesize[plane];
            for (int x = 0; x < w; x++) {
                unsigned value = x * x + 3 * y + ((x + 7 * tick) ^ (y + 3 * tick)) + 59 * plane + 11 * tick;
                if (depth == 8)
                    row[x] = value;
                else
                    ((uint16_t *)row)[x] = value & 1023;
            }
        }
    }
}

int main(int argc, char **argv)
{
    if (argc != 11)
        return 2;
    const AVCodec *encoder = avcodec_find_encoder_by_name("libxeve");
    AVCodecContext *c = avcodec_alloc_context3(encoder);
    AVPacket *packet = av_packet_alloc();
    AVFrame *f = av_frame_alloc();
    FILE *stream = fopen(argv[1], "wb");
    int depth = atoi(argv[2]), bf = atoi(argv[3]), mode = atoi(argv[4]), flags = atoi(argv[5]);
    int frames = atoi(argv[6]), countdown = atoi(argv[7]), w = atoi(argv[8]), h = atoi(argv[9]);
    const char *profile = argv[10];
    AVDictionary *opts = NULL;
    if (!encoder || !c || !packet || !f || !stream)
        return 2;
    av_log_set_level(AV_LOG_WARNING);
    c->width = w; c->height = h;
    c->pix_fmt = depth == 8 ? AV_PIX_FMT_YUV420P : AV_PIX_FMT_YUV420P10;
    c->framerate = (AVRational){30000, 1001};
    c->time_base = av_inv_q(c->framerate);
    c->gop_size = 8;
    c->max_b_frames = bf;
    c->bit_rate = 450000;
    c->thread_count = 1;
    if (countdown >= 0) {
        c->opaque = &countdown;
        c->get_encode_buffer = fail_allocation;
    }
    av_dict_set(&opts, "preset", "fast", 0);
    av_dict_set(&opts, "profile", profile, 0);
    av_dict_set_int(&opts, "rc_mode", mode, 0);
    av_dict_set(&opts, "qp", "29", 0);
    av_dict_set(&opts, "crf", "26", 0);
    av_dict_set_int(&opts, "hash", flags & 1, 0);
    av_dict_set_int(&opts, "sei_info", (flags >> 1) & 1, 0);
    if (flags & 4)
        av_dict_set(&opts, "xeve-params", "not_a_parameter=123", 0);
    int ret = avcodec_open2(c, encoder, &opts);
    printf("open %d\n", ret);
    av_dict_free(&opts);
    if (ret < 0)
        goto done;
    f->width = w; f->height = h; f->format = c->pix_fmt;
    if (av_frame_get_buffer(f, 64) < 0)
        return 2;
    for (int i = 0; i < frames; i++) {
        if (av_frame_make_writable(f) < 0)
            return 2;
        pattern(f, depth, i);
        f->pts = 2 * i + 3;
        ret = avcodec_send_frame(c, f);
        printf("send %d\n", ret);
        if (ret < 0 || packets(c, packet, stream) < 0)
            goto done;
    }
    ret = avcodec_send_frame(c, NULL);
    printf("flush %d\n", ret);
    if (ret >= 0)
        packets(c, packet, stream);
    ret = avcodec_send_frame(c, NULL);
    printf("drained %d\n", ret);
done:
    av_packet_free(&packet);
    av_frame_free(&f);
    avcodec_free_context(&c);
    return fclose(stream) || ferror(stdout);
}
