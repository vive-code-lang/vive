/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/imgutils.h"
#include "libavutil/mastering_display_metadata.h"
#include "libavutil/opt.h"
#include "libavutil/pixdesc.h"
#include "libavutil/stereo3d.h"

static void raw(const uint8_t *src, size_t n)
{
    if (fwrite(src, 1, n, stdout) != n)
        exit(2);
}

static int packets(AVCodecContext *ctx, AVPacket *pkt)
{
    int ret;
    while ((ret = avcodec_receive_packet(ctx, pkt)) >= 0) {
        printf("packet %d %d %lld %lld %d\n", pkt->size, pkt->flags, (long long)pkt->pts,
               (long long)pkt->dts, pkt->side_data_elems);
        for (int i = 0; i < pkt->side_data_elems; i++) {
            printf("side %d %zu\n", pkt->side_data[i].type, pkt->side_data[i].size);
            raw(pkt->side_data[i].data, pkt->side_data[i].size);
        }
        raw(pkt->data, pkt->size);
        av_packet_unref(pkt);
    }
    return ret;
}

static AVFrame *image(const AVCodecContext *ctx, int index, int negative, int metadata, int change_palette)
{
    AVFrame *frame = av_frame_alloc();
    frame->format = ctx->pix_fmt;
    frame->width = ctx->width;
    frame->height = ctx->height;
    frame->pts = index;
    if (av_frame_get_buffer(frame, 32) < 0)
        exit(2);
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(ctx->pix_fmt);
    int bytes = av_image_get_linesize(ctx->pix_fmt, frame->width, 0);
    int bpp = (av_get_bits_per_pixel(desc) + 7) / 8;
    if (negative) {
        frame->data[0] += (frame->height - 1) * frame->linesize[0];
        frame->linesize[0] = -frame->linesize[0];
    }
    for (int y = 0; y < frame->height; ++y) {
        uint8_t *row = frame->data[0] + y*frame->linesize[0];
        for (int i = 0; i < bytes; ++i) {
            int x = i/bpp, k = i%bpp;
            int box = index >= 2 && y >= index && y < index+7 && x >= index && x < index+9;
            int channel = 19*x + 7*y + 88*k + 3*(x^y) + 51*box;
            row[i] = channel;
            if ((desc->flags & AV_PIX_FMT_FLAG_ALPHA) && k >= bpp - (desc->comp[0].depth + 7)/8)
                row[i] = (x+y) % 9 ? 255 : box ? 0 : channel;
        }
    }
    if (ctx->pix_fmt == AV_PIX_FMT_PAL8) {
        uint32_t *palette = (uint32_t *)frame->data[1];
        for (unsigned i = 0; i < 256; ++i)
            palette[i] = ((i % 11 == 1 ? 0u : 255u) << 24) | (i << 16) | ((255-i)<<8) | i;
        if (change_palette && index)
            palette[0] ^= 1;
    }
    if (metadata) {
        AVStereo3D *stereo = av_stereo3d_create_side_data(frame);
        stereo->type = AV_STEREO3D_SIDEBYSIDE;
        stereo->flags = AV_STEREO3D_FLAG_INVERT;
        AVContentLightMetadata *light = av_content_light_metadata_create_side_data(frame);
        light->MaxCLL = 700;
        light->MaxFALL = 345;
        AVMasteringDisplayMetadata *master = av_mastering_display_metadata_create_side_data(frame);
        master->has_luminance = master->has_primaries = 1;
        master->max_luminance = (AVRational){ 2100, 1 };
        master->min_luminance = (AVRational){ 7, 10000 };
        for (int c = 0; c < 3; c++)
            for (int j = 0; j < 2; j++)
                master->display_primaries[c][j] = (AVRational){ 23 + 11*c + 3*j, 100 };
        master->white_point[0] = (AVRational){ 3127, 10000 };
        master->white_point[1] = (AVRational){ 3290, 10000 };
        if (metadata == 1) {
            AVFrameSideData *icc = av_frame_new_side_data(frame, AV_FRAME_DATA_ICC_PROFILE, 137);
            memset(icc->data, 0x47, icc->size);
            av_dict_set(&icc->metadata, "name", "checked encoder profile", 0);
        }
        frame->color_primaries = AVCOL_PRI_BT709;
        frame->color_trc = metadata == 1 ? AVCOL_TRC_IEC61966_2_1 : AVCOL_TRC_SMPTE2084;
        frame->color_range = AVCOL_RANGE_JPEG;
    }
    return frame;
}

int main(int argc, char **argv)
{
    if (argc != 11)
        return 2;
    const AVCodec *codec = avcodec_find_encoder_by_name(argv[1]);
    if (!codec) return 2;
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    ctx->pix_fmt = av_get_pix_fmt(argv[2]);
    ctx->width = atoi(argv[3]);
    ctx->height = atoi(argv[4]);
    ctx->time_base = (AVRational){1, 25};
    ctx->sample_aspect_ratio = (AVRational){4, 3};
    ctx->thread_count = 1;
    ctx->compression_level = atoi(argv[8]);
    if (atoi(argv[6]))
        ctx->flags |= AV_CODEC_FLAG_INTERLACED_DCT;
    if (av_opt_set_int(ctx->priv_data, "pred", atoi(argv[5]), 0) < 0)
        return 2;
    int metadata = atoi(argv[9]);
    if (metadata) {
        ctx->bits_per_raw_sample = 5;
        av_opt_set_int(ctx->priv_data, "dpi", 96, 0);
    }
    if (avcodec_open2(ctx, codec, NULL) < 0)
        return 2;
    AVPacket *pkt = av_packet_alloc();
    int count = codec->id == AV_CODEC_ID_APNG ? 5 : 1;
    for (int i = 0; i < count; ++i) {
        AVFrame *frame = image(ctx, i, atoi(argv[7]), metadata, atoi(argv[10]));
        int ret = avcodec_send_frame(ctx, frame);
        printf("send %d\n", ret);
        av_frame_free(&frame);
        printf("receive %d\n", packets(ctx, pkt));
        if (ret < 0)
            break;
    }
    printf("finish %d\n", avcodec_send_frame(ctx, NULL));
    printf("receive %d\n", packets(ctx, pkt));
    av_packet_free(&pkt);
    avcodec_free_context(&ctx);
    return ferror(stdout);
}
