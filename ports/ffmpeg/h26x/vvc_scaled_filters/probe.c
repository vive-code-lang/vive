/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/cpu.h"
#include "libavcodec/vvc/data.h"
#include "libavcodec/vvc/dsp.h"

static unsigned rng = 1;
static unsigned random_word(void)
{
    rng = rng * 1664525U + 1013904223U;
    return rng;
}

static int sample(const uint8_t *p, int unit)
{
    if (unit == 1) return *p;
    uint16_t value;
    memcpy(&value, p, 2);
    return value;
}

static void store(uint8_t *p, int unit, int value)
{
    if (unit == 1) *p = value;
    else { uint16_t v = value; memcpy(p, &v, 2); }
}

static const int8_t *table(int chroma, int n)
{
    return chroma ? &ff_vvc_inter_chroma_filters[n % VVC_INTER_CHROMA_FILTER_TYPES][0][0] :
                    &ff_vvc_inter_luma_filters[n % VVC_INTER_LUMA_FILTER_TYPES][0][0];
}

/* Evaluate each output directly in two dimensions. The 16-bit intermediate
 * is part of the codec. No scratch layout or row reuse is assumed. */
static int prediction(const uint8_t *source, int ss, int unit, int depth,
                      int x, int y, int taps, const int8_t *hf, const int8_t *vf)
{
    int sum = 0;
    const uint8_t *first = source + (y >> 10) * ss + (x >> 10) * unit;
    for (int j = 0; j < taps; j++) {
        int h = 0;
        for (int k = 0; k < taps; k++) h += hf[k] * sample(first + k * unit, unit);
        sum += vf[j] * (int16_t)(h >> (depth - 8));
        first += ss;
    }
    return sum >> 6;
}

static int run(const VVCInterDSPContext *d, int depth, int chroma, int index, int trial, int mode, int pristine)
{
    static const int steps[] = {128, 565, 1024, 1537, 2048, 8192, 993};
    const int taps = chroma ? 4 : 8, before = taps / 2 - 1, unit = 1 + (depth != 8);
    const int w = 2 << index, h = pristine ? 4 : (1 << (trial % 5));
    const int xp = (trial * 33 + 3) & 1023, yp = (trial * 65 + 33) & 1023;
    const int dx = steps[trial % 7], dy = steps[(trial + 2) % 7];
    const int x = (trial & 1 ? -1048576 : 33554432) + xp;
    const int y = (trial & 1 ? 1048576 : -33554432) + yp;
    const int last_x = (xp + (w - 1) * dx) >> 10;
    const int last_y = (yp + (h - 1) * dy) >> 10;
    const int end_y = (yp + h * dy) >> 10;
    const int src_height = end_y + (last_y == end_y), rows = src_height + taps - 1;
    const int pitch = (last_x + taps + 3 + trial % 7) * unit;
    const int ss = trial & 2 ? -pitch : pitch;
    const int out_unit = mode ? unit : 2, out_pitch = mode ? (w + 7) * out_unit : 128 * 2;
    const int ds = mode && (trial & 4) ? -out_pitch : out_pitch;
    const int cap = h * out_pitch + 64;
    const int phases = chroma ? 32 : 16;
    const int denom = pristine ? 3 : trial % 8;
    const int weight = pristine ? 8 : (trial % 4 == 0 ? -(trial % 127 + 1) : (1 << denom) + trial % 17);
    const int offset = pristine ? 0 : (trial % 3 == 0 ? -127 : trial % 3 == 1 ? 127 : 0);
    const int8_t *hf = table(chroma, trial), *vf = table(chroma, trial + 3);
    uint8_t *storage = malloc(rows * pitch), *out = malloc(cap), *expected = malloc(cap);
    if (!storage || !out || !expected) exit(2);
    uint8_t *start = storage + (ss < 0 ? (rows - 1) * pitch : 0);
    uint8_t *src = start + before * ss + before * unit;
    int dst0 = 32 + (ds < 0 ? (h - 1) * out_pitch : 0);
    for (int row = 0; row < rows; row++)
        for (int col = 0; col < pitch / unit; col++)
            store(storage + row * pitch + col * unit, unit, pristine ? 29 : random_word() >> (32 - depth));
    memset(out, 0xa5, cap);
    memset(expected, 0xa5, cap);
    if (!mode) d->put_scaled[chroma][index]((int16_t *)(out + dst0),src,ss,src_height,x,y,dx,dy,h,hf,vf,w);
    else if (mode == 1) d->put_uni_scaled[chroma][index](out + dst0,ds,src,ss,src_height,x,y,dx,dy,h,hf,vf,w);
    else d->put_uni_w_scaled[chroma][index](out + dst0,ds,src,ss,src_height,x,y,dx,dy,h,denom,weight,offset,hf,vf,w);
    for (int row = 0; row < h; row++) {
        for (int col = 0; col < w; col++) {
            int fx = xp + col * dx, fy = yp + row * dy, phase_shift = 6 - chroma;
            int hidx = (fx >> phase_shift) & (phases - 1);
            int vidx = (fy >> phase_shift) & (phases - 1);
            int v = prediction(start, ss, unit, depth, fx, fy, taps, hf + hidx * taps, vf + vidx * taps);
            if (mode) {
                int shift = 14 - depth + (mode == 2 ? denom : 0);
                int factor = mode == 2 ? weight : 1, bias = mode == 2 ? offset * (1 << (depth - 8)) : 0;
                v = ((v * factor + (1 << (shift - 1))) >> shift) + bias;
                if (v < 0) v = 0;
                if (v >= 1 << depth) v = (1 << depth) - 1;
            }
            store(expected + dst0 + row * ds + col * out_unit, out_unit, v);
        }
    }
    int same = !memcmp(out, expected, cap);
    if (pristine) printf("constant-field neutral weight: actual=%d expected=%d equal=%d\n",
                         sample(out + dst0, out_unit), sample(expected + dst0, out_unit), same);
    else if (!same) {
        int at = 0; while (at < cap && out[at] == expected[at]) at++;
        fprintf(stderr, "depth=%d chroma=%d width=%d trial=%d mode=%d offset=%d got=%u expected=%u\n",
                depth,chroma,w,trial,mode,at,out[at],expected[at]);
        exit(1);
    }
    free(storage); free(out); free(expected);
    return 1;
}

int main(int argc, char **argv)
{
    unsigned cases = 0;
    int pristine = argc == 2 && !strcmp(argv[1], "original");
    av_force_cpu_flags(0);
    for (int depth = 8; depth <= 12; depth += 2) {
        VVCDSPContext dsp = {0};
        ff_vvc_dsp_init(&dsp, depth);
        if (pristine) { run(&dsp.inter,depth,0,1,0,2,1); break; }
        for (int chroma = 0; chroma <= 1; chroma++)
            for (int index = 0; index < 7; index++)
                for (int trial = 0; trial < 32; trial++)
                    for (int mode = 0; mode < 3; mode++)
                        cases += run(&dsp.inter,depth,chroma,index,trial,mode,0);
    }
    if (!pristine) printf("%u registered DSP planes match the separable convolution oracle including untouched storage\n",cases);
    return 0;
}
