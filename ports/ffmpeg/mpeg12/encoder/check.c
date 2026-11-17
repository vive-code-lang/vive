/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include "libavutil/log.h"
#include "libavutil/mem.h"
#include "libavutil/opt.h"
#include "libavutil/stereo3d.h"
#include "libavcodec/avcodec.h"
#include "libavcodec/mpeg12.h"

static int packets(AVCodecContext *c, AVPacket *packet)
{
    int count = 0, ret;
    while ((ret = avcodec_receive_packet(c, packet)) >= 0) {
        int64_t head[] = { packet->size, packet->flags, packet->pts, packet->dts };
        fwrite(head, sizeof(head), 1, stdout);
        fwrite(packet->data, packet->size, 1, stdout);
        av_packet_unref(packet);
        count++;
    }
    return ret == AVERROR(EAGAIN) || ret == AVERROR_EOF ? count : -1;
}

static int encode(int k, int *packets_seen)
{
    int mpeg2 = k & 1;
    const AVCodec *codec = avcodec_find_encoder(mpeg2 ? AV_CODEC_ID_MPEG2VIDEO : AV_CODEC_ID_MPEG1VIDEO);
    AVCodecContext *c = avcodec_alloc_context3(codec);
    AVFrame *f = av_frame_alloc();
    AVPacket *packet = av_packet_alloc();
    c->width = 48;
    c->height = 32;
    c->pix_fmt = mpeg2 && (k & 2) ? AV_PIX_FMT_YUV422P : AV_PIX_FMT_YUV420P;
    c->time_base = (k & 4) ? (AVRational){1001, 30000} : (AVRational){1,25};
    c->gop_size = 2;
    c->max_b_frames = k % 3;
    c->bit_rate = 400000;
    c->thread_count = 1;
    c->flags |= AV_CODEC_FLAG_BITEXACT;
    c->sample_aspect_ratio = (AVRational){3 + k % 17, 2 + k % 11};
    c->color_primaries = AVCOL_PRI_BT709;
    c->color_trc = AVCOL_TRC_BT709;
    c->colorspace = AVCOL_SPC_BT709;
    if (k & 2) {
        c->intra_matrix = av_malloc_array(64, sizeof(*c->intra_matrix));
        c->inter_matrix = av_malloc_array(64, sizeof(*c->inter_matrix));
        for (int i = 0; i < 64; i++) {
            c->intra_matrix[i] = 8 + i;
            c->inter_matrix[i] = 80 - i;
        }
    }
    av_opt_set_int(c->priv_data, "scan_offset", !!(k & 4), 0);
    if (mpeg2) {
        av_opt_set_int(c->priv_data, "seq_disp_ext", k % 3 - 1, 0);
        av_opt_set_int(c->priv_data, "a53cc", 1, 0);
    }
    switch (k / 16) {
    case 1: c->time_base = (AVRational){7, 191}; c->strict_std_compliance = FF_COMPLIANCE_EXPERIMENTAL; break;
    case 2: c->time_base = (AVRational){7, 191}; break;
    case 3:
        if (k & 2) {
            c->level = 4;
        } else if (k & 4) {
            av_opt_set_int(c->priv_data, "drop_frame_timecode", 1, 0);
        } else {
            c->profile = AV_PROFILE_MPEG2_MAIN;
            c->pix_fmt = AV_PIX_FMT_YUV422P;
        }
        break;
    }
    int ret = avcodec_open2(c, codec, NULL);
    int32_t open[] = { k, ret, c->profile, c->level };
    fwrite(open, sizeof(open), 1, stdout);
    if (ret >= 0) {
        f->format = c->pix_fmt; f->width = c->width; f->height = c->height;
        if (av_frame_get_buffer(f, 32) < 0)
            return -1;
        AVStereo3D *stereo = av_stereo3d_create_side_data(f);
        stereo->type = k % 7;
        AVPanScan *pan = (AVPanScan *)av_frame_new_side_data(f, AV_FRAME_DATA_PANSCAN, sizeof(*pan))->data;
        pan->width = (c->width + k % 3) << 4;
        pan->height = (c->height + 2) << 4;
        int size = k % 4 ? 3 * (k % 32) : 7;
        AVFrameSideData *cc = av_frame_new_side_data(f, AV_FRAME_DATA_A53_CC, size);
        for (int i = 0; i < size; i++)
            cc->data[i] = 0xf0 ^ (i + k);
        for (int t = 0; t < 4; t++) {
            if (av_frame_make_writable(f) < 0)
                return -1;
            for (int plane = 0; plane < 3; plane++) {
                int h = c->height / (plane && c->pix_fmt == AV_PIX_FMT_YUV420P ? 2 : 1);
                for (int y = 0; y < h; y++)
                    for (int x = 0; x < c->width / (plane ? 2 : 1); x++)
                        f->data[plane][f->linesize[plane] * y + x] = 173 * plane + x * (y + t) + 49 * t + k;
            }
            f->pts = t;
            if (avcodec_send_frame(c, f) < 0 || (ret = packets(c, packet)) < 0)
                return -1;
            *packets_seen += ret;
        }
        if (avcodec_send_frame(c, NULL) < 0 || (ret = packets(c, packet)) < 0)
            return -1;
        *packets_seen += ret;
        ret = 1;
    } else {
        ret = 0;
    }
    av_packet_free(&packet); av_frame_free(&f); avcodec_free_context(&c);
    return ret;
}

int main(void)
{
    av_log_set_level(AV_LOG_QUIET);
    int opened = 0, packets_seen = 0;
    const AVRational rates[] = { {0,0},{0,1},{1,0},{-1,7},{1,-7},{25,1},{30000,1001},
                                 {13,1},{75000,1001},{191,7},{2147483647,2147483646} };
    for (unsigned i = 0; i < sizeof(rates)/sizeof(*rates); i++)
        for (int flags = 0; flags < 8; flags++) {
            int v[] = {-99,-99,-99};
            ff_mpeg12_find_best_frame_rate(rates[i], &v[0], flags & 1 ? &v[1] : NULL,
                                           flags & 2 ? &v[2] : NULL, flags >> 2);
            fwrite(v, sizeof(v), 1, stdout);
        }
    for (int i = 0; i < 64; i++) {
        int ok = encode(i, &packets_seen);
        if (ok < 0)
            return 1;
        opened += ok;
    }
    fprintf(stderr, "88 rate cases, %d accepted and %d rejected encoder configurations, %d packets\n",
            opened, 64 - opened, packets_seen);
    return ferror(stdout) || !opened || opened == 64 || packets_seen != 4 * opened;
}
