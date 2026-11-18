/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/frame.h"
#include "libavutil/hdr_dynamic_metadata.h"
#include "libavutil/opt.h"
#include "libavutil/pixdesc.h"
#include "libavutil/mem.h"

static unsigned sessions, packets, alphas, hdrs, copied, rejections;
static void bytes(const void *p, size_t n) { if (n && fwrite(p, 1, n, stdout) != n) abort(); }
static void word(uint64_t n) { bytes(&n, sizeof(n)); }

static int receive(AVCodecContext *ctx, AVPacket *pkt)
{
    int r;
    while ((r = avcodec_receive_packet(ctx, pkt)) == 0) {
        packets++;
        word(0x504b54); word(pkt->pts); word(pkt->dts); word(pkt->duration); word(pkt->flags);
        word(pkt->size); bytes(pkt->data, pkt->size);
        word((uintptr_t)pkt->opaque); word(!!pkt->opaque_ref);
        if (pkt->opaque_ref) { copied++; word(pkt->opaque_ref->size); bytes(pkt->opaque_ref->data, pkt->opaque_ref->size); }
        word(pkt->side_data_elems);
        for (int i = 0; i < pkt->side_data_elems; i++) {
            const AVPacketSideData *s = &pkt->side_data[i];
            word(s->type); word(s->size); bytes(s->data, s->size);
            alphas += s->type == AV_PKT_DATA_MATROSKA_BLOCKADDITIONAL;
            hdrs += s->type == AV_PKT_DATA_DYNAMIC_HDR10_PLUS;
        }
        av_packet_unref(pkt);
    }
    word(r);
    return r == AVERROR(EAGAIN) || r == AVERROR_EOF ? 0 : r;
}

static AVFrame *picture(AVCodecContext *ctx, unsigned id, int rois)
{
    AVFrame *f = av_frame_alloc();
    if (!f) abort();
    f->format = ctx->pix_fmt; f->width = ctx->width; f->height = ctx->height;
    f->pts = (int64_t)id * 3 - 5; f->duration = id % 4 == 0 ? 0 : 2 + id % 3;
    f->color_range = id & 1 ? AVCOL_RANGE_MPEG : AVCOL_RANGE_JPEG;
    if (id % 9 == 0) f->pict_type = AV_PICTURE_TYPE_I;
    if (av_frame_get_buffer(f, 32) < 0) abort();
    const AVPixFmtDescriptor *fmt = av_pix_fmt_desc_get(f->format);
    for (int p = 0; p < 4 && f->data[p]; p++) {
        unsigned h = p == 1 || p == 2 ? (unsigned)f->height >> fmt->log2_chroma_h : (unsigned)f->height;
        for (unsigned y = 0; y < h; y++) {
            uint8_t *row = f->data[p] + y * f->linesize[p];
            if (fmt->comp[0].depth > 8) {
                for (int x = 0; x < f->linesize[p] / 2; x++)
                    ((uint16_t *)row)[x] = (x * (p + 1) + y * 17 + id * 27 + (x ^ y)) & 1023;
            } else for (int x = 0; x < f->linesize[p]; x++) row[x] = x * (p + 1) + y * 17 + id * 27 + (x ^ y);
        }
    }
    f->opaque = (void *)(uintptr_t)(id + 41);
    f->opaque_ref = av_buffer_alloc(4); if (!f->opaque_ref) abort();
    memcpy(f->opaque_ref->data, &id, 4);
    if (ctx->color_trc == AVCOL_TRC_SMPTE2084 && id % 3 != 1) {
        AVDynamicHDRPlus *h = av_dynamic_hdr_plus_create_side_data(f);
        if (!h) abort();
        memset(h, 0, sizeof(*h)); h->application_version = 1; h->itu_t_t35_country_code = 0xb5;
    }
    if (rois && id % 5 != 1) {
        AVFrameSideData *sd = av_frame_new_side_data(f, AV_FRAME_DATA_REGIONS_OF_INTEREST, 3 * sizeof(AVRegionOfInterest));
        if (!sd) abort();
        AVRegionOfInterest *r = (AVRegionOfInterest *)sd->data;
        for (int i = 0; i < 3; i++)
            r[i] = (AVRegionOfInterest){ .self_size = sizeof(*r), .top = i * 7, .left = i * 9,
                                        .bottom = f->height - i * 9, .right = f->width - i * 5,
                                        .qoffset = { (i - 1) * 3 - 1, 9 } };
    }
    if (id % 4 == 1) av_dict_set(&f->metadata, "vp8-flags", "  +0bytes", 0);
    if (id % 5 == 2) av_dict_set(&f->metadata, "temporal_id", "0tail", 0);
    return f;
}

static int run(const char *codec_name, unsigned mode, int pass, char **stats)
{
    const AVCodec *codec = avcodec_find_encoder_by_name(codec_name);
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVPacket *pkt = av_packet_alloc();
    AVDictionary *options = NULL;
    if (!codec || !ctx || !pkt) abort();
    ctx->width = mode == 4 ? 96 : 80; ctx->height = 64;
    ctx->time_base = (AVRational){ 1, 30 }; ctx->framerate = (AVRational){ 30, 1 };
    ctx->thread_count = 1; ctx->bit_rate = 185000; ctx->gop_size = 12;
    ctx->pix_fmt = mode == 2 ? AV_PIX_FMT_YUVA420P : mode == 3 ? AV_PIX_FMT_YUV420P10 : AV_PIX_FMT_YUV420P;
    ctx->color_trc = mode == 3 ? AVCOL_TRC_SMPTE2084 : AVCOL_TRC_BT709;
    ctx->flags |= AV_CODEC_FLAG_BITEXACT | AV_CODEC_FLAG_COPY_OPAQUE | AV_CODEC_FLAG_PSNR;
    if (pass == 1) ctx->flags |= AV_CODEC_FLAG_PASS1;
    if (pass == 2) { ctx->flags |= AV_CODEC_FLAG_PASS2; ctx->stats_in = *stats; }
    const int realtime = mode != 1 && !pass;
    /* VP8 realtime uses elapsed wall time to select speed unless cpu-used is negative. */
    av_dict_set(&options, "deadline", realtime ? "realtime" : "good", 0);
    av_dict_set(&options, "cpu-used", realtime && codec->id == AV_CODEC_ID_VP8 ? "-4" : "6", 0);
    av_dict_set(&options, "lag-in-frames", mode == 1 || pass ? "8" : "0", 0);
    av_dict_set(&options, "auto-alt-ref", mode == 1 || pass ? "1" : "0", 0);
    if (mode == 4)
        av_dict_set(&options, "ts-parameters", "ts_number_layers=3:ts_target_bitrate=80,130,185:ts_rate_decimator=4,2,1:ts_periodicity=4:ts_layer_id=0,2,1,2:ts_layering_mode=3", 0);
    if (!strcmp(codec_name, "libvpx-vp9")) av_dict_set(&options, "aq-mode", "0", 0);
    int rc = avcodec_open2(ctx, codec, &options);
    word(mode); word(pass); word(codec->id); word(rc); av_dict_free(&options);
    if (rc < 0) goto done;
    sessions++;
    for (unsigned i = 0; i < 20; ++i) {
        if (i == 7 && mode == 0) ctx->qmax = 45;
        if (i == 7 && mode == 5) ctx->qmax = 99;
        AVFrame *f = picture(ctx, i, mode == 0 || mode == 2);
        if (mode == 6 && i == 7) f->pts = -7;
        rc = avcodec_send_frame(ctx, f); word(rc); av_frame_free(&f);
        if (rc < 0) goto done;
        rc = receive(ctx, pkt); if (rc < 0) goto done;
    }
    rc = avcodec_send_frame(ctx, NULL); word(rc);
    if (rc >= 0) rc = receive(ctx, pkt);
    if (pass == 1 && rc >= 0 && ctx->stats_out) {
        *stats = av_strdup(ctx->stats_out); if (!*stats) abort();
        word(strlen(*stats)); bytes(*stats, strlen(*stats));
    }
    for (int i = 0; i < 3; i++) word(ctx->error[i]);
done:
    word(rc); rejections += rc < 0; ctx->stats_in = NULL;
    av_packet_free(&pkt); avcodec_free_context(&ctx); return rc;
}

int main(void)
{
    av_log_set_level(AV_LOG_QUIET);
    const char *names[] = { "libvpx", "libvpx-vp9" };
    int two_pass = 0;
    for (unsigned i = 0; i < 2; ++i) {
        char *stats = NULL;
        for (unsigned j = 0; j < 7; ++j) {
            if (j == 3 && !i) continue;
            int ret = run(names[i], j, 0, &stats);
            if (j == 0 && ret < 0) return 1;
        }
        if (run(names[i], 1, 1, &stats) >= 0 && stats && run(names[i], 1, 2, &stats) >= 0) two_pass++;
        av_free(stats);
    }
    fprintf(stderr, "sessions=%u packets=%u alpha-packets=%u hdr-packets=%u opaque-packets=%u two-pass=%d refusals=%u\n",
            sessions, packets, alphas, hdrs, copied, two_pass, rejections);
    return !packets || !alphas || !copied || !two_pass;
}
