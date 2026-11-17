/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "config.h"
#include "libavutil/cpu.h"
#include "libavcodec/hevc/dsp.h"
#include "hevc_mc_adapter.h"

static uint32_t rng = 1721;
static unsigned rnd(void)
{
    rng = rng * 1664525 + 1013904223;
    return rng >> 12;
}

typedef struct {
    uint8_t *dst;
    const uint8_t *src;
    const int16_t *ref;
    ptrdiff_t ds, ss;
    int i, w, h, mx, my, denom, w0, w1, o0, o1;
} MotionCase;

#define RUN(P) do {                                                           \
    int x = !!v->mx, y = !!v->my, i = v->i, h = v->h, w = v->w;             \
    switch (mode) {                                                           \
    case 0: dsp->put_hevc_##P[i][y][x]((int16_t*)v->dst, v->src, v->ss, h,  \
                                      v->mx, v->my, w); break;                \
    case 1: dsp->put_hevc_##P##_uni[i][y][x](v->dst, v->ds, v->src, v->ss,   \
                                      h, v->mx, v->my, w); break;             \
    case 2: dsp->put_hevc_##P##_uni_w[i][y][x](v->dst, v->ds, v->src, v->ss, \
               h, v->denom, v->w1, v->o1, v->mx, v->my, w); break;          \
    case 3: dsp->put_hevc_##P##_bi[i][y][x](v->dst, v->ds, v->src, v->ss,    \
               v->ref, h, v->mx, v->my, w); break;                           \
    case 4: dsp->put_hevc_##P##_bi_w[i][y][x](v->dst, v->ds, v->src, v->ss,  \
               v->ref, h, v->denom, v->w0, v->w1, v->o0, v->o1,             \
               v->mx, v->my, w); break;                                      \
    }                                                                         \
} while (0)

static void run(HEVCDSPContext *dsp, MotionCase *v, int chroma, int mode)
{
    if (chroma) RUN(epel);
    else RUN(qpel);
}

int main(void)
{
    static const unsigned widths[] = { 2, 4, 6, 8, 12, 16, 24, 32, 48, 64 };
    static const unsigned depths[] = { 8, 9, 10, 12 };
    int count = 0;
    av_force_cpu_flags(0);
    for (unsigned d = 0; d < sizeof(depths)/sizeof(depths[0]); d++) {
        int depth = depths[d], unit = depth > 8 ? 2 : 1;
        int limit = (1 << depth) - 1;
        HEVCDSPContext a, b;
        uint16_t source[20*80], out1[10*80], out2[10*80];
        int16_t ref[64*8];
        ff_hevc_dsp_init(&a, depth);
        b = a;
        ff_vive_hevc_mc_init(&b, depth);
        for (unsigned k = 0; k < sizeof(source)/sizeof(*source); k++) {
            unsigned pix = k % 11 == 0 ? 0 : k % 11 == 1 ? limit : rnd() & limit;
            if (unit == 1) ((uint8_t *)source)[k] = pix;
            else source[k] = pix;
        }
        for (unsigned k = 0; k < sizeof(ref)/sizeof(*ref); k++) ref[k] = rnd();
        for (int c = 0; c < 2; c++)
            for (int i = 0; i < 10; i++)
                for (int x = 0; x < (c ? 8 : 4); x++)
                    for (int y = 0; y < (c ? 8 : 4); y++)
                        for (int mode = 0; mode < 5; mode++) {
                            MotionCase v = { .w=widths[i], .h=5, .i=i, .mx=x, .my=y,
                                .ref=ref, .denom=rnd() & 7, .w0=(int)(rnd() % 255) - 127,
                                .w1=(int)(rnd() % 255) - 127, .o0=(int)(rnd() % 256) - 128,
                                .o1=(int)(rnd() % 256) - 128 };
                            int reverse_source = rnd() & 1, reverse_dest = (rnd() & 1) && mode;
                            v.ss = unit * (reverse_source ? -80 : 80);
                            v.ds = unit * (reverse_dest ? -80 : 80);
                            v.src = (uint8_t *)source + unit * (6 + (reverse_source ? 12 : 4)*80);
                            unsigned origin = reverse_dest ? unit * (v.h-1)*80 : 0;
                            memset(out1, 0xa7, sizeof(out1));
                            memcpy(out2, out1, sizeof(out1));
                            v.dst = (uint8_t *)out1 + origin;
                            run(&a, &v, c, mode);
                            v.dst = (uint8_t *)out2 + origin;
                            run(&b, &v, c, mode);
                            if (memcmp(out1, out2, sizeof(out1))) {
                                fprintf(stderr, "depth %d width %d chroma %d x %d y %d mode %d\n",
                                        depth,v.w,c,x,y,mode);
                                return 1;
                            }
                            count++;
                        }
    }
    /* A two-axis filter finishes its horizontal scratch plane before writing
     * any destination pixels. Equal and shifted source/destination must keep
     * that read-before-write behaviour across the checked ABI boundary. */
    for (int depth = 8; depth <= 12; depth++) {
        if (depth == 11) continue;
        HEVCDSPContext a, b;
        ff_hevc_dsp_init(&a, depth);
        b = a;
        ff_vive_hevc_mc_init(&b, depth);
        uint16_t first[80*24], second[80*24];
        int16_t ref[64*8];
        const int unit = 1 + (depth > 8);
        for (int i = 0; i < 64*8; i++) ref[i] = rnd();
        for (int c = 0; c < 2; c++)
        for (int mode = 1; mode < 5; mode++)
        for (int shift = -1; shift <= 1; shift++)
        for (int rev = 0; rev < 2; rev++) {
            for (int i = 0; i < 80*24; i++)
                first[i] = unit == 1 ? rnd() : rnd() & ((1u << depth) - 1);
            memcpy(second, first, sizeof(first));
            int origin = ((rev ? 14 : 5)*80 + 8)*unit;
            MotionCase v = { .w=16, .h=7, .i=5, .mx=1, .my=2, .ref=ref,
                    .ds=(rev ? -80 : 80)*unit, .ss=(rev ? -80 : 80)*unit,
                    .denom=2, .w0=-5, .w1=7, .o0=2, .o1=-3 };
            v.src=(uint8_t *)first+origin;
            v.dst=(uint8_t *)first+origin+shift*unit;
            run(&a,&v,c,mode);
            v.src=(uint8_t *)second+origin;
            v.dst=(uint8_t *)second+origin+shift*unit;
            run(&b,&v,c,mode);
            if (memcmp(first,second,sizeof(first))) {
                fprintf(stderr,"overlap depth %d chroma %d mode %d shift %d reverse %d\n",
                        depth,c,mode,shift,rev);
                return 1;
            }
            count++;
        }
    }
    printf("%d stock/Surface HEVC motion comparisons matched\n", count);
    return 0;
}
