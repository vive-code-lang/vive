/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define HAVE_AV_CONFIG_H 1
#include <math.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/av1_levels.c"
int av1_levels_fate(void);
#define main av1_levels_fate
#include "libavcodec/tests/av1_levels.c"
#undef main

int main(void)
{
    static const int widths[] = {0, 176, 320, 640, 1280, 1920, 2048, 2816, 4352, 8192, 16384, 16385};
    static const int heights[] = {0, 144, 240, 360, 576, 720, 1080, 2160, 4096, 8704, 8705};
    if (av1_levels_fate()) return 1;
    for (unsigned i=0; i<FF_ARRAY_ELEMS(av1_levels); ++i) {
        const AV1LevelDescriptor *d = &av1_levels[i];
        printf("%s %u %u %u %u %"PRIu64" %"PRIu64" %u %g %g %u %u %u %u\n", d->name, d->level_idx,
               d->max_pic_size,d->max_h_size,d->max_v_size,d->max_display_rate,d->max_decode_rate,
               d->max_header_rate,d->main_mbps,d->high_mbps,d->main_cr,d->high_cr,d->max_tiles,d->max_tile_cols);
        for (unsigned w=0; w<FF_ARRAY_ELEMS(widths); ++w)
            for (unsigned h=0; h<FF_ARRAY_ELEMS(heights); ++h) {
                int area = widths[w]*heights[h];
                float threshold = area ? (float)d->max_display_rate / area : 24;
                float rates[] = {0, nextafterf(threshold,0), threshold, nextafterf(threshold, INFINITY)};
                for (unsigned f = 0; f<FF_ARRAY_ELEMS(rates); ++f)
                    for (int offset=-1; offset<=1; ++offset) {
                        int tier = (w+h)%2;
                        double mbps = tier ? d->high_mbps : d->main_mbps;
                        const AV1LevelDescriptor *got = ff_av1_guess_level((int64_t)(mbps*1000000)+offset,tier,
                                  widths[w],heights[h],(int)d->max_tiles + offset,(int)d->max_tile_cols + offset,rates[f]);
                        printf("%d\n",got ? got->level_idx : -1);
                    }
            }
    }
    return ferror(stdout) != 0;
}
