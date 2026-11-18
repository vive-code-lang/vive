/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Compare each transform direction separately against the unmodified FFmpeg object. */
#include "config.h"
#include "libavcodec/jpeg2000dwt.h"
#include "j2k_wavelet.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int compare(int w, int h, int x, int y, int levels, int kind, int inverse)
{
    DWTContext s = { 0 };
    int border[2][2] = { {x,x+w}, {y,y+h} };
    size_t count = (size_t)w * h;
    size_t line_count = (w > h ? w : h) + (kind == FF_DWT53 ? 6 : 12);
    uint32_t *ref = calloc(count, 4), *got = calloc(count, 4);
    uint32_t *line = calloc(line_count, 4);
    uint32_t seed = (1 + w * 71 + h * 19 + x * 31 + levels);
    int failed = 0;
    if (ff_jpeg2000_dwt_init(&s, border, levels, kind) < 0)
        return 1;
    for (size_t i = 0; i < count; ++i) {
        int value;
        seed = seed * 1664525U + 1013904223U;
        value = (int)(seed >> 18) - 8192;
        if (kind == FF_DWT97) {
            float f = (float)value * 0.3125f;
            memcpy(ref + i, &f, sizeof(f));
        } else {
            ref[i] = (uint32_t)value;
        }
    }
    memcpy(got, ref, count * 4);
    if (inverse) ff_dwt_decode(&s, ref);
    else ff_dwt_encode(&s, ref);
    if (!vive_j2k_wavelet((uint8_t *)got, count*4, (uint8_t *)line, line_count*4,
                          (const uint8_t *)s.linelen, sizeof(s.linelen),
                          (const uint8_t *)s.mod, sizeof(s.mod),
                          levels, kind, inverse, HAVE_BIGENDIAN)) {
        fprintf(stderr,"refusal %dx%d origin %d,%d levels %d kind %d inverse %d\n",w,h,x,y,levels,kind,inverse);
        failed = 1;
    } else if (memcmp(got, ref, count * 4)) {
        size_t i = 0;
        while (got[i] == ref[i]) i++;
        fprintf(stderr,"mismatch %dx%d origin %d,%d levels %d kind %d inverse %d at %zu got %08x stock %08x\n",
                w,h,x,y,levels,kind,inverse,i,got[i],ref[i]);
        failed = 1;
    }
    ff_dwt_destroy(&s);
    free(ref); free(got); free(line);
    return failed;
}

int main(void)
{
    const int shapes[][2] = {{1,1},{1,9},{10,1},{2,2},{3,5},{7,6},{17,33},{32,17},{65,63}};
    int cases = 0;
    for (size_t j = 0; j < sizeof(shapes)/sizeof(*shapes); j++)
        for (int kind=0; kind<3; kind++)
            for (int inverse=0; inverse<2; inverse++)
                for (int phases=0; phases<4; phases++)
                    for (int levels=0; levels<5; levels++) {
                        int same = compare(shapes[j][0], shapes[j][1], phases & 1, phases >> 1, levels, kind, inverse);
                        if (same) return 1;
                        cases++;
                    }
    printf("%d coefficient arrays match FFmpeg byte for byte\n",cases);
    return 0;
}
