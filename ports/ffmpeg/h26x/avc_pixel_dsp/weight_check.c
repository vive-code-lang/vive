/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "config.h"
#include "libavcodec/h264dsp.h"
#include "libavutil/cpu.h"
#include "avc_pixel_dsp_adapter.h"
#include <stdio.h>
#include <string.h>

enum { PITCH = 27, ROWS = 64 };
typedef union Plane {
    uint16_t words[PITCH * ROWS];
    uint8_t bytes[2 * PITCH * ROWS];
} Plane;

static void fill(Plane *p, int depth)
{
    unsigned mask = (1U << depth) - 1;
    memset(p, 0xeb, sizeof(*p));
    for (size_t i = 0; i < FF_ARRAY_ELEMS(p->words); i++) {
        unsigned v = ((i % 7 == 0) ? 0 : (i % 11 == 0) ? mask : i * 971u + (i >> 2) * 241u) & mask;
        if (depth == 8) p->bytes[i] = v;
        else p->words[i] = v;
    }
}

static void swap_order(Plane *p)
{
    for (size_t i = 0; i < FF_ARRAY_ELEMS(p->words); i++)
        p->words[i] = av_bswap16(p->words[i]);
}

static int opposite_order(Plane *p, int source, int dest, int pitch, int h, int w, int depth,
                          int bi, int denom, int wd, int ws, int offset)
{
    intptr_t last = (h - 1) * pitch;
    intptr_t lo = FFMIN(last, 0);
    int span = (FFMAX(last, 0) - lo + w) * 2;
    uint8_t *dst = p->bytes + (dest + lo) * 2;
    if (!bi)
        return vive_avc_weight_block(dst, span, -lo*2, pitch*2, w, h, depth, !HAVE_BIGENDIAN,
                                     denom, wd, offset);
    FFViveOverlapView in = ff_vive_overlap_view(p->bytes + (source + lo) * 2, span, dst, span);
    return vive_avc_biweight_block(in.prefix, in.before, in.suffix, in.after, dst, span,
                                   in.middle, in.shared, -lo*2, pitch*2, w, h, depth, !HAVE_BIGENDIAN,
                                   denom, wd, ws, offset);
}

int main(void)
{
    static const int depths[] = {8, 9, 10, 12, 14};
    static const int heights[] = {-1, 0, 1, 2, 4, 8, 16};
    static const int weights[][3] = {
        {0, 0, -128}, {0, 0, 127}, {1, 1, 0}, {1, 1, -1},
        {-128, 127, -128}, {127, -128, 127}, {-128, -128, 255}, {128, 128, -255},
        {-3, 7, -3}, {37, 27, 0}, {31, 33, -1}, {63, 1, 1}, {-5, 0, 127},
    };
    static const int displacement[] = { 27 * 30, 0, 1, -1, PITCH + 2, -PITCH - 2 };
    unsigned cases = 0, swapped = 0;
    av_force_cpu_flags(0);
    for (size_t di = 0; di < FF_ARRAY_ELEMS(depths); di++) {
        int depth = depths[di], unit = 1 + (depth > 8);
        H264DSPContext stock = {0}, checked = {0};
        ff_h264dsp_init(&stock, depth, 1);
        avc_pixel_dsp_init(&checked, depth, 1);
        Plane initial;
        fill(&initial, depth);
        for (int tab = 0; tab < 4; tab++)
        for (size_t hi = 0; hi < FF_ARRAY_ELEMS(heights); hi++)
        for (int sign = -1; sign <= 1; sign += 2)
        for (int denom = 0; denom <= 7; denom++)
        for (size_t wi = 0; wi < FF_ARRAY_ELEMS(weights); wi++)
        for (int bi = 0; bi <= 1; bi++) {
            int width = 16 >> tab, h = heights[hi], stride = sign * PITCH * unit;
            stride += unit == 2 && wi == 5;
            int wd = weights[wi][0], ws = weights[wi][1], offset = weights[wi][2];
            int dst = PITCH * (sign < 0 ? 19 : 4) + 3;
            size_t count = bi ? FF_ARRAY_ELEMS(displacement) : 1;
            for (size_t alias = 0; alias < count; alias++) {
                int src = dst + displacement[alias];
                Plane a = initial, b = initial;
                if (bi) {
                    stock.biweight_pixels_tab[tab](a.bytes+dst*unit, a.bytes+src*unit, stride,
                                                   h, denom, wd, ws, offset);
                    checked.biweight_pixels_tab[tab](b.bytes+dst*unit, b.bytes+src*unit, stride,
                                                     h, denom, wd, ws, offset);
                } else {
                    stock.weight_pixels_tab[tab](a.bytes+dst*unit, stride, h, denom, wd, offset);
                    checked.weight_pixels_tab[tab](b.bytes+dst*unit, stride, h, denom, wd, offset);
                }
                if (memcmp(&a, &b, sizeof(a))) {
                    size_t i = 0;
                    while (a.bytes[i] == b.bytes[i]) i++;
                    fprintf(stderr, "depth=%d width=%d height=%d stride=%d denom=%d wd=%d ws=%d "
                                    "offset=%d bi=%d alias=%d byte=%zu stock=%u Surface=%u\n",
                            depth,width,h,stride,denom,wd,ws,offset,bi,
                            displacement[alias],i,a.bytes[i],b.bytes[i]);
                    return 1;
                }
                if (unit == 2 && h == 8 && wi == 9) {
                    b = initial;
                    swap_order(&b);
                    if (!opposite_order(&b,src,dst,sign*PITCH,h,width,depth,bi,denom,wd,ws,offset))
                        return 2;
                    swap_order(&b);
                    if (memcmp(&a, &b, sizeof(a))) return 3;
                    swapped++;
                }
                cases++;
            }
        }
    }
    printf("%u complete-plane weight/biweight comparisons and %u opposite-byte-order cases\n",
           cases, swapped);
    return 0;
}
