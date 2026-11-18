/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Compare FFmpeg's actual private ROI and metadata entry points. Both builds
 * use libvpx's installed structure definitions.
 */
#include "libavcodec/libvpxenc.c"
#include <stdio.h>

static int recording = 1;
static uint32_t seed = 0x4ed5a83f;
static uint32_t next(void) { seed ^= seed << 13; seed ^= seed >> 17; seed ^= seed << 5; return seed; }
static void bytes(const void *p, size_t n) { if (recording && n && fwrite(p, 1, n, stdout) != n) abort(); }
static void word(uint64_t x) { bytes(&x, sizeof(x)); }

static void regions(AVCodecContext *avctx, unsigned k)
{
    const unsigned count = 1 + next() % 18, stride = sizeof(AVRegionOfInterest) + 8 * (k % 3);
    const int w = 31 + next() % 225, h = 17 + next() % 157, block = k & 1 ? 8 : 16;
    AVFrameSideData sd = { .size = count * stride, .data = av_mallocz(count * stride) };
    if (!sd.data) abort();
    for (unsigned i = 0; i < count; i++) {
        AVRegionOfInterest *r = (AVRegionOfInterest *)(sd.data + i * stride);
        r->self_size = stride; r->top = (int)(next() % (h + 10)) - 12; r->left = (int)(next() % (w + 16)) - 25;
        r->right = r->left + next() % (w + 16); r->bottom = r->top + next() % (h + 18);
        r->qoffset = (AVRational){ (int)(next() % 259) - 129, 1 + (int)(next() % 143) };
        if (i % 4 == 2) r->qoffset = (AVRational){ 1, 63 };
    }
    AVRegionOfInterest *first = (AVRegionOfInterest *)sd.data;
    if (k % 71 == 0) first->self_size = 0;
    if (k % 101 == 0) first->qoffset.den = 0;
    if (k % 73 == 0) sd.size--;
    vpx_roi_map_t map;
    int rc = set_roi_map(avctx, &sd, w, h, &map, block, k & 1 ? 8 : 4);
    word(rc);
    if (!rc) {
        word(map.cols); word(map.rows); bytes(map.delta_q, sizeof(map.delta_q));
        bytes(map.roi_map, (size_t)map.cols * map.rows); av_free(map.roi_map);
    }
    av_free(sd.data);
}

static void metadata(AVCodecContext *avctx, const vpx_codec_enc_cfg_t *cfg, unsigned k)
{
    VPxContext *ctx = avctx->priv_data;
    AVFifo *fifo = av_fifo_alloc2(1 + k % 4, sizeof(FrameData), 0);
    AVFrame *f = av_frame_alloc();
    AVPacket *p = av_packet_alloc();
    if (!fifo || !f || !p) abort();
    ctx->encoder.config.enc = cfg;
    ctx->drop_threshold = (k & 7) - 3; ctx->screen_content_mode = k % 4;
    avctx->color_trc = k & 2 ? AVCOL_TRC_SMPTE2084 : AVCOL_TRC_BT709;
    avctx->flags = k & 1 ? AV_CODEC_FLAG_COPY_OPAQUE : 0;
    for (unsigned i = 0; i < 7; i++) {
        f->pts = i * 3; f->duration = 2 * i + k % 11;
        f->opaque = (void *)(uintptr_t)(1 + k * 9 + i);
        if ((i + k) % 3) {
            f->opaque_ref = av_buffer_alloc(3); if (!f->opaque_ref) abort();
            memset(f->opaque_ref->data, i + 7, 3);
        }
        if ((i + k) % 4) {
            AVFrameSideData *sd = av_frame_new_side_data(f, AV_FRAME_DATA_DYNAMIC_HDR_PLUS, 7);
            if (!sd) abort();
            memset(sd->data, k + i, sd->size);
        }
        word(frame_data_submit(avctx, fifo, f)); av_frame_unref(f);
        if (!(i & 1)) continue;
        p->pts = (i - (k % (i + 1))) * 3;
        word(frame_data_apply(avctx, fifo, p)); word(p->duration); word((uintptr_t)p->opaque);
        word(!!p->opaque_ref); if (p->opaque_ref) bytes(p->opaque_ref->data, p->opaque_ref->size);
        size_t n = 0; uint8_t *hdr = av_packet_get_side_data(p, AV_PKT_DATA_DYNAMIC_HDR10_PLUS, &n);
        word(n); bytes(hdr, n); av_packet_unref(p);
        word(av_fifo_can_read(fifo));
    }
    fifo_free(&fifo); word(fifo == NULL); av_packet_free(&p); av_frame_free(&f);
}

int main(int argc, char **argv)
{
    int first = argc > 1 ? atoi(argv[1]) : 0, last = argc > 2 ? atoi(argv[2]) : 8192;
    const char *group = argc > 3 ? argv[3] : "all";
    av_log_set_level(AV_LOG_QUIET);
    AVCodecContext *c[2] = { avcodec_alloc_context3(&ff_libvpx_vp8_encoder.p), avcodec_alloc_context3(&ff_libvpx_vp9_encoder.p) };
    if (!c[0] || !c[1]) abort();
    for (unsigned i = 0; i < (unsigned)last; ++i) {
        recording = (int)i >= first && strcmp(group, "metadata");
        regions(c[i & 1], i);
        vpx_codec_enc_cfg_t cfg = { .g_bit_depth = i % 3 ? VPX_BITS_10 : VPX_BITS_8 };
        recording = (int)i >= first && strcmp(group, "roi");
        metadata(c[i & 1], &cfg, i);
    }
    avcodec_free_context(&c[0]); avcodec_free_context(&c[1]);
    return 0;
}
