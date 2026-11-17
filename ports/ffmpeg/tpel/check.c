/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavcodec/tpeldsp.h"

void tpel_checked_init(TpelDSPContext *);

int main(void)
{
    TpelDSPContext original = { 0 }, checked = { 0 };
    uint8_t src[1024], seed[1024], expected[1024], observed[1024];
    static const int widths[] = { 2, 4, 8, 16, 7 };
    unsigned rng = 7, count = 0;
    ff_tpeldsp_init(&original);
    tpel_checked_init(&checked);
    for (int pass = 0; pass < 32; ++pass) {
        int pitch = 22 + pass % 7, stride = pass & 1 ? -pitch : pitch;
        int origin = (stride < 0 ? 22 : 2) * pitch + 2;
        for (unsigned i = 0; i < sizeof(src); ++i) {
            rng = 1664525 * rng + 1013904223;
            src[i] = pass % 6 == 0 ? 255 : pass % 6 == 1 ? 0 : pass % 6 == 2 ? (i & 1) * 255 : rng >> 24;
            seed[i] = rng >> 16;
        }
        for (int avg = 0; avg <= 1; ++avg) {
            tpel_mc_func *a = avg ? original.avg_tpel_pixels_tab : original.put_tpel_pixels_tab;
            tpel_mc_func *b = avg ? checked.avg_tpel_pixels_tab : checked.put_tpel_pixels_tab;
            for (int phase = 0; phase < 11; ++phase) {
                if (!a[phase] || !b[phase]) {
                    if (a[phase] != b[phase]) return 1;
                    continue;
                }
                for (unsigned i = 0; i < sizeof(widths) / sizeof(widths[0]); ++i) {
                    int width = widths[i], height = 1 + (pass * 7 + width) % 16;
                    memcpy(expected, seed, sizeof(seed)); memcpy(observed, seed, sizeof(seed));
                    a[phase](expected + origin, src + origin, stride, width, height);
                    b[phase](observed + origin, src + origin, stride, width, height);
                    if (memcmp(expected, observed, sizeof(seed))) {
                        fprintf(stderr, "phase %d avg %d shape %dx%d stride %d\n", phase, avg, width, height, stride);
                        return 1;
                    }
                    ++count;
                }
            }
        }
    }
    printf("%u prediction blocks matched all 18 registered third-pixel callbacks\n", count);
    return 0;
}
