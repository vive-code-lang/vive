/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/cpu.h"
#include "libavutil/log.h"
#include "libswscale/swscale.h"
#include "libswscale/swscale_internal.h"
#include "../test_frame.h"

/* A valid custom matrix can point red into the green table. Exercise
 * the carry in both a separate destination and an in-place luma row. */
static int dither_carries(void)
{
    const struct { enum AVPixelFormat fmt; unsigned bytes; } formats[] = {
        {AV_PIX_FMT_RGB4, 1}, {AV_PIX_FMT_BGR4, 1}, {AV_PIX_FMT_RGB4_BYTE, 1},
        {AV_PIX_FMT_BGR4_BYTE, 1}, {AV_PIX_FMT_RGB8, 1}, {AV_PIX_FMT_BGR8, 1},
        {AV_PIX_FMT_RGB444, 2}, {AV_PIX_FMT_BGR444, 2}, {AV_PIX_FMT_RGB555, 2},
        {AV_PIX_FMT_BGR555, 2}, {AV_PIX_FMT_RGB565, 2}, {AV_PIX_FMT_BGR565, 2},
    };
    uint8_t y[64 * 5], u[32 * 4], v[32 * 4], out[64 * 4];
    const uint8_t *src[] = {y, u, v, NULL};
    int ss[] = {64, 32, 32, 0}, ds[] = {64, 0, 0, 0};
    int matrix[] = {1150000, 132201, 25675, 53279};
    unsigned count = 0;
    memset(u, 128, sizeof(u));
    memset(v, 255, sizeof(v));
    for (unsigned f = 0; f < sizeof(formats) / sizeof(*formats); ++f) {
        SwsContext *ctx = sws_getContext(16, 4, AV_PIX_FMT_YUV420P, 16, 4, formats[f].fmt,
                                         SWS_POINT, NULL, NULL, NULL);
        if (!ctx || sws_setColorspaceDetails(ctx, matrix, 1, matrix, 0, 0, 65536, 65536) < 0)
            return -1;
        const SwsInternal *c = sws_internal(ctx);
        const unsigned step = formats[f].bytes, head = YUVRGB_TABLE_HEADROOM;
        uintptr_t base = (uintptr_t)c->yuvTable;
        size_t size = 3 * (1024 + 2 * YUVRGB_TABLE_LUMA_HEADROOM) * step;
        uintptr_t channel[] = {(uintptr_t)c->table_rV[head + 255],
            (uintptr_t)c->table_gU[head + 128] + c->table_gV[head + 255],
            (uintptr_t)c->table_bU[head + 128]};
        /* Aliased writes can replace any luma sample. Every possible luma,
         * including the largest dither offset, must remain in the allocation. */
        for (int i = 0; i < 3; ++i)
            if (channel[i] < base || channel[i] + (255 + 220 + 1) * step > base + size)
                return -1;
        for (int alias = 0; alias <= 1; ++alias) {
            uint8_t *dst[] = {alias ? y + 1 : out, NULL, NULL, NULL};
            memset(y, 220, sizeof(y));
            memset(out, 0x93, sizeof(out));
            if (sws_scale(ctx, src, ss, 0, 4, dst, ds) != 4 ||
                fwrite(dst[0], sizeof(out), 1, stdout) != 1)
                return -1;
            ++count;
        }
        sws_freeContext(ctx);
    }
    return count;
}

/* Change the table and controls after constructing the context. A checked
 * default, an adjusted contrast and an arbitrary matrix can be consecutive
 * calls through the same selected callback. Compare padding as well as RGB. */
int main(int argc, char **argv)
{
    const struct { enum AVPixelFormat src, dst; } formats[] = {
        {AV_PIX_FMT_YUV420P, AV_PIX_FMT_RGB24}, {AV_PIX_FMT_YUV422P, AV_PIX_FMT_RGB24},
        {AV_PIX_FMT_YUV420P, AV_PIX_FMT_RGBA},  {AV_PIX_FMT_YUV422P, AV_PIX_FMT_RGBA},
        {AV_PIX_FMT_YUVA420P, AV_PIX_FMT_ARGB}, {AV_PIX_FMT_YUVA420P, AV_PIX_FMT_BGRA},
        {AV_PIX_FMT_YUV420P, AV_PIX_FMT_RGB48LE}, {AV_PIX_FMT_YUV422P, AV_PIX_FMT_BGR48BE},
        {AV_PIX_FMT_YUVA420P, AV_PIX_FMT_GBRP}, {AV_PIX_FMT_YUV422P, AV_PIX_FMT_RGB565},
        {AV_PIX_FMT_YUV420P, AV_PIX_FMT_MONOBLACK}, {AV_PIX_FMT_YUV420P, AV_PIX_FMT_RGB4},
        {AV_PIX_FMT_NV12, AV_PIX_FMT_RGBA}, {AV_PIX_FMT_NV21, AV_PIX_FMT_GBRP},
    };
    unsigned changes = 0;
    const int matrices[] = { SWS_CS_ITU601, SWS_CS_ITU709, SWS_CS_BT2020, SWS_CS_ITU601, SWS_CS_ITU709 };
    const int widths[] = { 16, 21, 32 };
    uint8_t y[64*6], u[48*6], v[48*6], a[64*6], out[3][192*6];
    uint8_t *src[] = { y, u, v, a };
    uint8_t *dst[] = { out[0], out[1], out[2], NULL };
    int ss[] = { 64, 48, 48, 64 }, ds[] = { 192, 192, 192, 0 };
    if (argc != 2) return 1;
    if (!strcmp(argv[1], "lsx")) av_force_cpu_flags(AV_CPU_FLAG_LSX);
    else if (!strcmp(argv[1], "0")) av_force_cpu_flags(0);
    av_log_set_level(AV_LOG_ERROR);
    for (size_t i=0; i<sizeof(y); i++) { y[i]=(i*79+3)&255; a[i]=(i*71+83)&255; }
    for (size_t i=0; i<sizeof(u); i++) { u[i]=(i*11+231)&255; v[i]=(i*39+19)&255; }
    for (int width=0; width<3; width++) for (size_t f=0; f<sizeof(formats)/sizeof(*formats); f++) {
        struct SwsContext *ctx=sws_getContext(widths[width],6,formats[f].src,
                                              widths[width],6,formats[f].dst,SWS_BILINEAR,NULL,NULL,NULL);
        if (!ctx) return 1;
        const size_t slen[] = { sizeof(y), sizeof(u), sizeof(v), sizeof(a) };
        const size_t dlen[] = { sizeof(out[0]), sizeof(out[1]), sizeof(out[2]), 0 };
        AVFrame *in = sws_fixture_borrow_frame(formats[f].src, widths[width], 6, src, ss, src, slen);
        AVFrame *dest = sws_fixture_borrow_frame(formats[f].dst, widths[width], 6, dst, ds, dst, dlen);
        if (sws_frame_start(ctx, dest, in) < 0) return 1;
        av_frame_free(&in);
        av_frame_free(&dest);
        for (int i=0; i<5; i++) for (int full=0; full<2; full++) {
            int table[4];
            memcpy(table,sws_getCoefficients(matrices[i]),sizeof(table));
            if (i==3) table[0]+=700;
            if (sws_setColorspaceDetails(ctx,table,full,table,1,i==1?1409:(i==3?-799:0),
                                         i==1?59000:65536,i==1?71000:65536)<0) return 1;
            memset(out,0x93,sizeof(out));
            if (sws_scale(ctx,(const uint8_t *const *)src,ss,0,6,dst,ds)!=6) return 1;
            if (fwrite(out,sizeof(out),1,stdout)!=1) return 1;
            ++changes;
        }
        sws_freeContext(ctx);
    }
    /* Red can address green's table and carry into another output byte.
     * With V zero, its origin can precede the allocation while Y brings the
     * actual entry back inside it. Every accessed sample below is backed. */
    for (int alpha = 0; alpha < 2; ++alpha) for (int test = 0; test < 3; ++test) {
        enum AVPixelFormat from = alpha ? AV_PIX_FMT_YUVA420P : AV_PIX_FMT_YUV420P;
        enum AVPixelFormat to = alpha ? AV_PIX_FMT_ARGB : AV_PIX_FMT_RGBA;
        SwsContext *ctx = sws_getContext(16, 4, from, 16, 4, to, SWS_POINT, NULL, NULL, NULL);
        if (!ctx) return 1;
        int matrix[] = {test == 0 ? 550000 : 1150000, 132201, 25675, 53279};
        memset(y, 220, sizeof(y));
        memset(u, 128, sizeof(u));
        memset(v, test == 0 ? 0 : 255, sizeof(v));
        memset(a, 127, sizeof(a));
        memset(out[0], 0x93, sizeof(out[0]));
        uint8_t *packed[] = {test == 2 ? y + 1 : out[0], NULL, NULL, NULL};
        int stride[] = {64, 0, 0, 0};
        if (sws_setColorspaceDetails(ctx, matrix, 1, matrix, 0, 0, 65536, 65536) < 0 ||
            sws_scale(ctx, (const uint8_t *const *)src, ss, 0, 4, packed, stride) != 4)
            return 1;
        if (fwrite(packed[0], 64 * 4, 1, stdout) != 1) return 1;
        ++changes;
        sws_freeContext(ctx);
    }
    int carries = dither_carries();
    if (carries < 0) return 1;
    fprintf(stderr,"colorspace changes %u\n",changes + carries);
    return 0;
}
