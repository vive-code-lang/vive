/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "../test_frame.h"
#include "libavutil/cpu.h"
#include "libavutil/pixdesc.h"
#include "libswscale/swscale.h"
#include <stdio.h>
#include <string.h>

enum { BANK = 2048, ARENA = 5 * BANK, W = 32, H = 6 };

static void image(enum AVPixelFormat from, enum AVPixelFormat to, int layout, unsigned flip)
{
    uint8_t memory[ARENA], *src[4] = {0}, *dst[4] = {0};
    uint8_t *base[] = {memory, memory, memory, memory};
    size_t extent[] = {ARENA, ARENA, ARENA, ARENA};
    int ss[4] = {0}, ds[4] = {0};
    for (size_t i = 0; i < sizeof(memory); i++) memory[i] = i * 37 + (i % 17) * 177;
    const AVPixFmtDescriptor *source = av_pix_fmt_desc_get(from);
    for (int p = 0; p < av_pix_fmt_count_planes(from); p++) {
        int pitch = (p ? 61 : 153), rows = p ? (H >> source->log2_chroma_h) : H;
        ss[p] = flip & (1 << p) ? -pitch : pitch;
        src[p] = memory + p * BANK + 200 + (ss[p] < 0 ? (rows - 1) * pitch : 0);
    }
    ds[0] = flip & 8 ? -157 : 157;
    dst[0] = memory + layout * BANK + 203 + (ds[0] < 0 ? (H - 1) * 157 : 0);
    SwsContext *c = sws_getContext(W, H, from, W, H, to, SWS_POINT, NULL, NULL, NULL);
    if (!c) exit(2);
    size_t sn[4] = {0}, dn[4] = {ARENA};
    for (int p = 0; src[p]; p++) sn[p] = extent[p];
    AVFrame *a = sws_fixture_borrow_frame(from, W, H, src, ss, base, sn);
    AVFrame *b = sws_fixture_borrow_frame(to, W, H, dst, ds, base, dn);
    if (sws_frame_start(c, b, a) < 0) exit(3);
    int ret = sws_scale(c, (const uint8_t *const *)src, ss, 0, H, dst, ds);
    fwrite(&ret, sizeof(ret), 1, stdout);
    fwrite(memory, 1, sizeof(memory), stdout);
    sws_freeContext(c);
    av_frame_free(&a);
    av_frame_free(&b);
}

int main(void)
{
    const enum AVPixelFormat from[] = {AV_PIX_FMT_NV12, AV_PIX_FMT_NV21, AV_PIX_FMT_YUV420P, AV_PIX_FMT_YUV422P};
    const enum AVPixelFormat to[] = {AV_PIX_FMT_RGBA, AV_PIX_FMT_ARGB, AV_PIX_FMT_BGRA, AV_PIX_FMT_ABGR};
    for (int s = 0; s < 4; s++)
        for (int d = 0; d < 4; d++)
            for (int plane = 0; plane < av_pix_fmt_count_planes(from[s]); plane++)
                for (int flip = 0; flip < 16; flip++)
                    image(from[s], to[d], plane, flip);
    return ferror(stdout) != 0;
}
