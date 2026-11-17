/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <errno.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

#include "libavcodec/avcodec.h"
#include "libavformat/avformat.h"
#include "libavutil/common.h"
#include "libavutil/error.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/md5.h"
#include "libavutil/mem.h"
#include "libavutil/pixdesc.h"

typedef struct {
    struct AVMD5 *plane, *stream;
    uint16_t *samples;
    unsigned int capacity;
} PictureHashes;

static void print_digest(struct AVMD5 *md5)
{
    uint8_t digest[16];
    av_md5_final(md5, digest);
    for (unsigned i = 0; i < sizeof(digest); ++i)
        printf("%02x", digest[i]);
}

/* H.266 output stores each active sample in one byte through eight bits
 * and in little-endian words above eight bits. Padding never participates. */
static int picture(PictureHashes *h, AVFrame *f)
{
    int ret = av_frame_apply_cropping(f, AV_FRAME_CROP_UNALIGNED);
    if (ret < 0)
        return ret;
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(f->format);
    if (!desc || (desc->nb_components != 1 && desc->nb_components != 3) ||
        desc->flags & (AV_PIX_FMT_FLAG_HWACCEL | AV_PIX_FMT_FLAG_RGB))
        return AVERROR(ENOSYS);

    printf("frame %d %d", f->width, f->height);
    for (int i = 0; i < desc->nb_components; ++i) {
        const AVComponentDescriptor *c = &desc->comp[i];
        int width = i ? AV_CEIL_RSHIFT(f->width, desc->log2_chroma_w) : f->width;
        int height = i ? AV_CEIL_RSHIFT(f->height, desc->log2_chroma_h) : f->height;
        int bytes = (c->depth + 7) / 8;
        int native = c->depth == 8 * bytes && c->step == bytes && !c->offset && !c->shift &&
                     !(desc->flags & AV_PIX_FMT_FLAG_BITSTREAM) &&
                     (bytes == 1 || !(desc->flags & AV_PIX_FMT_FLAG_BE));
        if (bytes != 1 && bytes != 2)
            return AVERROR(ENOSYS);
        if (!native) {
            av_fast_malloc(&h->samples, &h->capacity, (size_t)width * sizeof(*h->samples));
            if (!h->samples)
                return AVERROR(ENOMEM);
        }
        av_md5_init(h->plane);
        for (int y = 0; y < height; ++y) {
            const uint8_t *row = f->data[c->plane] + (ptrdiff_t)y * f->linesize[c->plane];
            if (!native) {
                av_read_image_line2(h->samples, (const uint8_t **)f->data, f->linesize,
                                    desc, 0, y, i, width, 0, sizeof(*h->samples));
                uint8_t *dst = (uint8_t *)h->samples;
                if (bytes == 1) {
                    for (int x = 0; x < width; ++x)
                        dst[x] = h->samples[x];
                } else {
                    for (int x = 0; x < width; ++x) {
                        uint16_t sample = h->samples[x];
                        AV_WL16(dst + 2 * x, sample);
                    }
                }
                row = dst;
            }
            av_md5_update(h->plane, row, (size_t)width * bytes);
            av_md5_update(h->stream, row, (size_t)width * bytes);
        }
        putchar(' ');
        print_digest(h->plane);
    }
    putchar('\n');
    return 0;
}

static int decode(AVCodecContext *c, AVFrame *f, AVPacket *pkt, PictureHashes *h)
{
    int ret = avcodec_send_packet(c, pkt);
    if (ret < 0)
        return ret;
    while ((ret = avcodec_receive_frame(c, f)) == 0) {
        ret = picture(h, f);
        av_frame_unref(f);
        if (ret < 0)
            return ret;
    }
    return ret == (pkt ? AVERROR(EAGAIN) : AVERROR_EOF) ? 0 : ret;
}

int main(int argc, char **argv)
{
    if (argc != 2) {
        fprintf(stderr, "usage: %s bitstream\n", argv[0]);
        return 2;
    }
    AVFormatContext *format = NULL;
    const AVCodec *vvc = avcodec_find_decoder_by_name("vvc");
    const AVInputFormat *input = av_find_input_format("vvc");
    AVCodecContext *codec = avcodec_alloc_context3(vvc);
    AVFrame *frame = av_frame_alloc();
    AVPacket *packet = av_packet_alloc();
    PictureHashes h = { .plane = av_md5_alloc(), .stream = av_md5_alloc() };
    int stream, ret = AVERROR(ENOMEM);
    if (!codec || !packet || !frame || !h.plane || !h.stream)
        goto done;
    if (!vvc || !input) {
        ret = AVERROR(ENOSYS);
        goto done;
    }
    av_md5_init(h.stream);
    av_log_set_level(AV_LOG_ERROR);
    if ((ret = avformat_open_input(&format, argv[1], input, NULL)) < 0 ||
        (ret = avformat_find_stream_info(format, NULL)) < 0 ||
        (stream = ret = av_find_best_stream(format, AVMEDIA_TYPE_VIDEO, -1, -1, NULL, 0)) < 0 ||
        (ret = avcodec_parameters_to_context(codec, format->streams[stream]->codecpar)) < 0)
        goto done;
    /* Preserve the exact signalled crop, including an unaligned left edge. */
    codec->apply_cropping = 0;
    if ((ret = avcodec_open2(codec, vvc, NULL)) < 0)
        goto done;
    while ((ret = av_read_frame(format, packet)) >= 0) {
        if (packet->stream_index == stream)
            ret = decode(codec, frame, packet, &h);
        av_packet_unref(packet);
        if (ret < 0)
            goto done;
    }
    if (ret != AVERROR_EOF || (ret = decode(codec, frame, NULL, &h)) < 0)
        goto done;
    printf("yuv ");
    print_digest(h.stream);
    putchar('\n');
    ret = ferror(stdout) ? AVERROR(EIO) : 0;
done:
    if (ret < 0)
        fprintf(stderr, "%s: %s\n", argv[1], av_err2str(ret));
    av_free(h.samples);
    av_free(h.plane);
    av_free(h.stream);
    av_frame_free(&frame);
    av_packet_free(&packet);
    avcodec_free_context(&codec);
    avformat_close_input(&format);
    return ret < 0;
}
