/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/frame.h"
#include "libavutil/hdr_dynamic_metadata.h"
#include "libswscale/lut3d.h"
#include "libswscale/swscale.h"

static uint32_t rng = 87654321;

static uint16_t sample(void)
{
    rng = 1664525 * rng + 1013904223;
    return rng >> 16;
}

static int stored(const void *buf, size_t n)
{
    return fwrite(buf, 1, n, stdout) == n;
}

static int interpolation(void)
{
    enum { W = 61, H = 5, WIDTH = 4 * W, PITCH = WIDTH + 7 };
    uint16_t src[H][PITCH], dst[H][PITCH];
    SwsLut3D *lut = ff_sws_lut3d_alloc();
    if (!lut) return 1;
    for (int b = 0; b < INPUT_LUT_SIZE; b++)
        for (int g = 0; g < INPUT_LUT_SIZE; g++)
            for (int r = 0; r < INPUT_LUT_SIZE; r++)
                lut->input[b][g][r] = (v3u16_t){ sample(), sample(), sample() };
    for (int t = 0; t < OUTPUT_LUT_SIZE_PT; t++)
        for (int p = 0; p < OUTPUT_LUT_SIZE_PT; p++)
            for (int i = 0; i < OUTPUT_LUT_SIZE_I; i++)
                lut->output[t][p][i] = (v3u16_t){ sample(), sample(), sample() };
    for (int i = 0; i < TONE_LUT_SIZE; i++)
        lut->tone_map[i] = (v2u16_t){ sample(), sample() >> 1 };
    const uint16_t edge[] = { 0, 1, 511, 512, 1023, 1024, 65534, 65535 };
    for (int y = 0; y < H; y++) {
        for (int i = 0; i < PITCH; i++) src[y][i] = sample();
        for (int x = 0; x < 24; x++)
            for (int k = 0; k < 3; k++) src[y][x * 4 + k] = edge[(x / (k + 1) + y) % 8];
    }
    for (int dynamic = 0; dynamic <= 1; dynamic++)
        for (int si = 0; si < 2; si++)
            for (int di = 0; di < 3; di++) {
                lut->dynamic = dynamic;
                int inv = di == 2 ? si : di;
                memcpy(dst, src, sizeof(dst));
                if (di != 2) memset(dst, 0xa5, sizeof(dst));
                const uint8_t *read = (const uint8_t *)(di == 2 ? dst : src)[si ? H - 1 : 0];
                uint8_t *write = (uint8_t *)dst[inv ? H - 1 : 0];
                ff_sws_lut3d_apply(lut, read, (si ? -1 : 1) * 2 * PITCH,
                                   write, (inv ? -1 : 1) * 2 * PITCH, W, H);
                if (!stored(dst, sizeof(dst))) return 1;
            }
    ff_sws_lut3d_free(&lut);
    return 0;
}

enum { FRAME_W = 19, FRAME_H = 9 };

static AVFrame *picture(int source)
{
    AVFrame *f = av_frame_alloc();
    if (!f) return NULL;
    f->format = AV_PIX_FMT_RGBA64;
    f->width = FRAME_W;
    f->height = FRAME_H;
    f->colorspace = AVCOL_SPC_RGB;
    f->color_range = AVCOL_RANGE_JPEG;
    f->color_trc = source ? AVCOL_TRC_SMPTE2084 : AVCOL_TRC_BT709;
    f->color_primaries = source ? AVCOL_PRI_BT2020 : AVCOL_PRI_BT709;
    if (av_frame_get_buffer(f, 0) < 0) abort();
    for (int y = 0; y < f->height; y++) {
        uint16_t *row = (uint16_t *)(f->data[0] + (ptrdiff_t)y * f->linesize[0]);
        for (int i = 0; i < f->width * 4; i++) row[i] = source ? sample() : 0;
    }
    return f;
}

static SwsColor color(enum AVColorPrimaries prim, enum AVColorTransferCharacteristic trc,
                      int black, int white)
{
    return (SwsColor){ .prim = prim, .trc = trc,
                       .gamut = av_csp_primaries_desc_from_id(prim)->prim,
                       .min_luma = {black, 1000}, .max_luma = {white, 1} };
}

static int routing(void)
{
    SwsColorMap base = { .src = color(AVCOL_PRI_BT709, AVCOL_TRC_BT709, 0, 203) };
    for (int intent = 0; intent < SWS_INTENT_NB; intent++)
        for (int variant = 0; variant < 8; variant++) {
            SwsColorMap map = base;
            map.dst = map.src;
            map.intent = intent;
            switch (variant) {
            case 1: map.dst.prim = AVCOL_PRI_BT2020; break;
            case 2: map.dst.trc = AVCOL_TRC_IEC61966_2_1; break;
            case 3: map.dst.min_luma = (AVRational){1, 1000}; break;
            case 4: map.dst.max_luma = (AVRational){100, 1}; break;
            case 5: map.dst.max_luma = (AVRational){2000, 1}; break;
            case 6: map.dst.gamut = av_csp_primaries_desc_from_id(AVCOL_PRI_BT2020)->prim; break;
            case 7: map.src.gamut = av_csp_primaries_desc_from_id(AVCOL_PRI_BT2020)->prim; break;
            }
            uint8_t noop = ff_sws_color_map_noop(&map);
            if (!stored(&noop, 1)) return 1;
        }
    SwsLut3D *lut = ff_sws_lut3d_alloc();
    if (!lut) return 1;
    const enum AVPixelFormat bad[][2] = {{AV_PIX_FMT_RGBA, AV_PIX_FMT_RGBA64},
                                        {AV_PIX_FMT_RGBA64, AV_PIX_FMT_GRAY16},
                                        {AV_PIX_FMT_NONE, AV_PIX_FMT_NONE}};
    for (int i = 0; i < 3; i++) {
        int err = ff_sws_lut3d_generate(lut, bad[i][0], bad[i][1], &base);
        if (err != AVERROR(EINVAL) || !stored(&err, sizeof(err))) return 1;
    }
    ff_sws_lut3d_free(&lut);
    return 0;
}

static int generated(void)
{
    enum { N = 7, I = 9, PT = 11 };
    v3u16_t in[N*N*N], out[PT*PT*I];
    v2u16_t tone[257];
    for (int intent = 0; intent < SWS_INTENT_NB; intent++) {
        SwsColorMap map = { .src = color(AVCOL_PRI_BT2020, AVCOL_TRC_SMPTE2084, 0, 4000),
                            .dst = color(AVCOL_PRI_BT709, AVCOL_TRC_BT709, 2, 203),
                            .intent = intent };
        if (ff_sws_color_map_generate_static(in, N, &map) || !stored(in, sizeof(in))) return 1;
        if (ff_sws_color_map_generate_dynamic(in, out, N, I, PT, &map)) return 1;
        if (!stored(in, sizeof(in)) || !stored(out, sizeof(out))) return 1;
        for (int mode = 0; mode < 3; mode++) {
            if (mode) {
                map.src.frame_peak = (AVRational){mode == 1 ? 100 : 1500, 1};
                map.src.frame_avg = (AVRational){mode == 1 ? 3 : 200, 1};
            }
            ff_sws_tone_map_generate(tone, 257, &map);
            if (!stored(tone, sizeof(tone))) return 1;
        }
    }
    return 0;
}

static int frames(void)
{
    for (int dynamic = 0; dynamic < 2; dynamic++) {
        AVFrame *src = picture(1), *dst = picture(0);
        SwsContext *ctx = sws_alloc_context();
        if (!src || !dst || !ctx) return 1;
        ctx->threads = 3;
        ctx->intent = SWS_INTENT_SATURATION;
        src->data[0] += (src->height - 1) * src->linesize[0];
        src->linesize[0] = -src->linesize[0];
        AVDynamicHDRPlus *hdr = NULL;
        if (dynamic) {
            hdr = av_dynamic_hdr_plus_create_side_data(src);
            if (!hdr) return 1;
            hdr->num_windows = 1;
            AVHDRPlusColorTransformParams *p = &hdr->params[0];
            for (int c = 0; c < 3; c++) p->maxscl[c] = (AVRational){0, 1};
            p->num_distribution_maxrgb_percentiles = 1;
            p->average_maxrgb = (AVRational){1, 20};
        }
        uint16_t first[FRAME_H][FRAME_W][4];
        for (int frame = 0; frame < 2; frame++) {
            if (hdr)
                hdr->params[0].distribution_maxrgb[0].percentile = (AVRational){frame + 1, 4};
            if (sws_scale_frame(ctx, dst, src) < 0) return 1;
            int changed = 0, refreshed = 0;
            for (int y = 0; y < dst->height; y++) {
                uint16_t *in = (uint16_t *)(src->data[0] + (ptrdiff_t)y * src->linesize[0]);
                uint16_t *out = (uint16_t *)(dst->data[0] + (ptrdiff_t)y * dst->linesize[0]);
                for (int i = 0; i < dst->width; i++, in += 4, out += 4) {
                    if (in[3] != out[3]) return 1;
                    changed |= memcmp(in, out, 6) != 0;
                    if (frame)
                        refreshed |= memcmp(first[y][i], out, 8) != 0;
                    else
                        memcpy(first[y][i], out, 8);
                    if (!stored(out, 8)) return 1;
                }
            }
            if (!changed || (frame && refreshed != dynamic)) return 1;
        }
        sws_free_context(&ctx);
        av_frame_free(&src);
        av_frame_free(&dst);
    }
    return 0;
}

int main(void)
{
    return interpolation() || routing() || generated() || frames();
}
