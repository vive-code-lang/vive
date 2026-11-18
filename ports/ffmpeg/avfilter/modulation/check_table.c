/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <math.h>
#include <stdio.h>
#include <string.h>
#include "config.h"
#include "libavfilter/generate_wave_table.h"
#include "libavutil/intfloat.h"
#include "modulation.h"

/* Link ff_generate_wave_table from the stock FFmpeg build, and the checked
 * worker from the candidate archive. Compare all four public storage kinds. */
int main(void)
{
    const enum AVSampleFormat formats[] = { AV_SAMPLE_FMT_S16, AV_SAMPLE_FMT_S32,
                                             AV_SAMPLE_FMT_FLT, AV_SAMPLE_FMT_DBL };
    const int sizes[] = { 0, 1, 3, 8, 29, 257 };
    const double limits[][2] = { {0, 1}, {-16731.5, 14473.25}, {5, 0} };
    const double phases[] = { 0, 1.5707963267948966, 4.71238898038469 };
    unsigned cases = 0;
    double baseline[257], candidate[257];
    for (int shape = 0; shape < 2; shape++)
        for (int kind = 0; kind < 4; kind++)
            for (size_t i = 0; i < sizeof(sizes) / sizeof(*sizes); i++)
                for (size_t j = 0; j < sizeof(limits) / sizeof(*limits); j++)
                    for (size_t k = 0; k < sizeof(phases) / sizeof(*phases); k++) {
                        int n = sizes[i];
                        size_t bytes = n * av_get_bytes_per_sample(formats[kind]);
                        double lo = limits[j][0], hi = limits[j][1], phase = phases[k];
                        ff_generate_wave_table(shape, formats[kind], baseline, n, lo, hi, phase);
                        if (!vive_modulation_table((uint8_t *)candidate, bytes, shape, kind,
                              av_double2int(lo), av_double2int(hi), av_double2int(phase),
                              HAVE_BIGENDIAN) || memcmp(candidate, baseline, bytes)) {
                            fprintf(stderr, "shape %d, kind %d, size %d, range %g..%g, phase %g\n",
                                    shape, kind, n, lo, hi, phase);
                            return 1;
                        }
                        cases++;
                    }
    printf("%u stock oscillator tables matched\n", cases);
    return 0;
}
