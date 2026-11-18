/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"
#include "libavutil/pixdesc.h"

enum { FRAMES = 21 };
static unsigned issued, released[FRAMES], seen[FRAMES], packets, delayed, reordered, draining;
static int64_t highest = INT64_MIN;
static FILE *stream;

static void fail(const char *reason)
{
    fprintf(stderr, "%s\n", reason);
    exit(1);
}

static void write_bytes(const void *p, size_t n)
{
    if (n && fwrite(p, 1, n, stream) != n) fail("write failed");
}

static void release(void *unused, uint8_t *data)
{
    released[*data]++;
    av_free(data);
}

static int deny_buffer(AVCodecContext *ctx, AVPacket *packet, int flags)
{
    return AVERROR(ENOMEM);
}

static AVFrameSideData *side(AVFrame *f, enum AVFrameSideDataType kind, size_t n)
{
    AVFrameSideData *sd = av_frame_new_side_data(f, kind, n);
    if (!sd) fail("side data allocation failed");
    return sd;
}

static AVFrame *picture(AVCodecContext *ctx, unsigned id, const char *mode)
{
    AVFrame *f = av_frame_alloc();
    if (!f) fail("frame allocation failed");
    f->width = ctx->width; f->height = ctx->height; f->format = ctx->pix_fmt;
    f->pts = (int64_t)id * 3 - 7;
    f->duration = 1 + id % 4;
    if (id == 0 || id == 12) f->pict_type = AV_PICTURE_TYPE_I;
    if (id == 4 || id == 16) f->pict_type = AV_PICTURE_TYPE_P;
    if (id == 2 || id == 14) f->pict_type = AV_PICTURE_TYPE_B;
    if (av_frame_get_buffer(f, 32) < 0) fail("pixel allocation failed");
    const AVPixFmtDescriptor *fmt = av_pix_fmt_desc_get(ctx->pix_fmt);
    int depth = fmt->comp[0].depth;
    for (int p = 0; p < 3; p++) {
        int w = f->width >> (p ? fmt->log2_chroma_w : 0);
        int h = f->height >> (p ? fmt->log2_chroma_h : 0);
        for (int y = 0; y < h; y++) {
            uint8_t *row = f->data[p] + y * f->linesize[p];
            for (int x = 0; x < w; x++) {
                unsigned sample = (x * 23 + y * 71 + id * 13 + (x * y ^ (id + p) * 97)) & ((1 << depth) - 1);
                if (depth == 8) row[x] = sample;
                else ((uint16_t *)row)[x] = sample;
            }
        }
    }
    uint8_t *token = av_malloc(1);
    if (!token) fail("token allocation failed");
    *token = id;
    f->opaque = (void *)(uintptr_t)(41 + id);
    f->opaque_ref = av_buffer_create(token, 1, release, NULL, 0);
    if (!f->opaque_ref) fail("token ref allocation failed");
    issued++;
    if (strcmp(mode, "no-roi")) {
        AVRegionOfInterest *r = (AVRegionOfInterest *)side(f, AV_FRAME_DATA_REGIONS_OF_INTEREST, 2 * sizeof(*r))->data;
        r[0] = (AVRegionOfInterest){ .self_size = sizeof(*r), .top = 9, .left = 7, .bottom = 61,
                                     .right = 83, .qoffset = {-1, 3} };
        r[1] = (AVRegionOfInterest){ .self_size = sizeof(*r), .top = 23, .left = 15, .bottom = f->height,
                                     .right = f->width, .qoffset = {2, 5} };
        if (!strcmp(mode, "invalid-roi")) r[1].qoffset.den = 0;
    }
    if (id % 4 == 0) {
        static const uint8_t uuid[] = "Vive-x265-uuid-A";
        for (int j = 0; j < 2; j++) {
            uint8_t *u = side(f, AV_FRAME_DATA_SEI_UNREGISTERED, sizeof(uuid) - 1 + 2)->data;
            memcpy(u, uuid, sizeof(uuid) - 1); u[16] = id; u[17] = 31 + j;
        }
        uint8_t *cc = side(f, AV_FRAME_DATA_A53_CC, 6)->data;
        memcpy(cc, (const uint8_t[]){ 0xfc, 0x94, 0x2f, 0xfd, 0x23, 0x61 }, 6);
    }
    return f;
}

static int receive(AVCodecContext *ctx, AVPacket *pkt)
{
    int ret;
    while ((ret = avcodec_receive_packet(ctx, pkt)) == 0) {
        if (pkt->pts < -7 || (pkt->pts + 7) % 3) fail("unexpected output timestamp");
        int id = (pkt->pts + 7) / 3;
        if (id >= (int)issued || seen[id]++ || pkt->duration != 1 + id % 4) fail("lost frame properties");
        if (ctx->flags & AV_CODEC_FLAG_COPY_OPAQUE) {
            if (released[id] || !pkt->opaque_ref || pkt->opaque_ref->size != 1 ||
                pkt->opaque_ref->data[0] != id || (uintptr_t)pkt->opaque != 41u + id) fail("lost reordered owner");
        } else if (pkt->opaque || pkt->opaque_ref) fail("unexpected opaque properties");
        printf("packet %d %"PRId64" %"PRId64" %"PRId64" %d %d %d\n",
               id, pkt->pts, pkt->dts, pkt->duration, pkt->flags, pkt->size, !!pkt->opaque_ref);
        for (int i = 0; i < pkt->side_data_elems; i++) {
            const AVPacketSideData *sd = &pkt->side_data[i];
            printf("side %d %zu ", sd->type, sd->size);
            for (size_t j = 0; j < sd->size; j++) printf("%02x", sd->data[j]);
            printf("\n");
        }
        size_t n;
        const uint8_t *stats = av_packet_get_side_data(pkt, AV_PKT_DATA_QUALITY_STATS, &n);
        if (!stats || n < 8) fail("missing encoder quality or picture type");
        printf("quality %"PRIu32" %d\n", AV_RL32(stats), stats[4]);
        write_bytes(pkt->data, pkt->size);
        if (pkt->pts < highest) reordered++;
        if (pkt->pts > highest) highest = pkt->pts;
        packets++;
        delayed += draining;
        av_packet_unref(pkt);
    }
    return ret;
}

int main(int argc, char **argv)
{
    if (argc != 4) return 2;
    const AVCodec *codec = avcodec_find_encoder_by_name("libx265");
    if (!codec) fail("libx265 unavailable");
    const char *mode = argv[1];
    enum AVPixelFormat fmt = av_get_pix_fmt(argv[2]);
    const enum AVPixelFormat *supported;
    int count;
    if (avcodec_get_supported_config(NULL, codec, AV_CODEC_CONFIG_PIX_FORMAT, 0, (const void **)&supported, &count) < 0)
        fail("libx265 pixel formats unavailable");
    int found = 0;
    for (int i = 0; i < count; i++) found |= fmt == supported[i];
    if (!found) { printf("unsupported %s\n", argv[2]); return 0; }

    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVPacket *pkt = av_packet_alloc();
    AVDictionary *opts = NULL;
    if (!ctx || !pkt || !(stream = fopen(argv[3], "wb"))) fail("client setup failed");
    av_log_set_level(AV_LOG_ERROR);
    ctx->width = 96; ctx->height = 72; ctx->pix_fmt = fmt;
    ctx->time_base = (AVRational){1, 30}; ctx->framerate = (AVRational){30, 1};
    ctx->flags |= AV_CODEC_FLAG_BITEXACT | AV_CODEC_FLAG_FRAME_DURATION;
    if (strcmp(mode, "no-copy")) ctx->flags |= AV_CODEC_FLAG_COPY_OPAQUE;
    if (!strcmp(mode, "global")) ctx->flags |= AV_CODEC_FLAG_GLOBAL_HEADER;
    if (!strcmp(mode, "no-buffer")) ctx->get_encode_buffer = deny_buffer;
    av_dict_set(&opts, "preset", "fast", 0);
    av_dict_set(&opts, "udu_sei", "1", 0); av_dict_set(&opts, "a53cc", "1", 0);
    av_dict_set(&opts, "forced-idr", !strcmp(mode, "global") ? "1" : "0", 0);
    av_dict_set(&opts, "x265-params", "log-level=error:info=0:aq-mode=1:qg-size=8:bframes=3:b-adapt=0:scenecut=0:keyint=48:min-keyint=1:rc-lookahead=5", 0);
    int ret = avcodec_open2(ctx, codec, &opts);
    if (ret < 0 || av_dict_count(opts)) fail("libx265 initialization failed");
    av_dict_free(&opts);
    printf("headers %d\n", ctx->extradata_size);
    write_bytes(ctx->extradata, ctx->extradata_size);
    int expected = !strcmp(mode, "invalid-roi") ? AVERROR(EINVAL) : !strcmp(mode, "no-buffer") ? AVERROR(ENOMEM) : 0;
    for (unsigned id = 0; id < FRAMES; id++) {
        AVFrame *frame = picture(ctx, id, mode);
        ret = avcodec_send_frame(ctx, frame);
        av_frame_free(&frame);
        if (ret < 0) break;
        ret = receive(ctx, pkt);
        if (ret != AVERROR(EAGAIN)) break;
    }
    if (ret == AVERROR(EAGAIN)) {
        draining = 1;
        ret = avcodec_send_frame(ctx, NULL);
        if (ret == 0) ret = receive(ctx, pkt);
    }
    if (ret != (expected ? expected : AVERROR_EOF)) fail("unexpected encoder return");
    if (!expected && (packets != FRAMES || !reordered || !delayed)) fail("missing delayed or reordered packets");
    av_packet_free(&pkt); avcodec_free_context(&ctx);
    for (unsigned i = 0; i < issued; i++) if (released[i] != 1) fail("opaque ref not released exactly once");
    printf("end %d %u %u %u %u\n", ret, packets, issued, delayed, reordered);
    return fclose(stream) != 0;
}
