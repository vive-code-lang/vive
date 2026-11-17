/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <stdio.h>
#include <string.h>
#include "tempo.h"

#define ff_af_atempo oracle_af_atempo
#include "libavfilter/af_atempo.c"

typedef struct Capture {
    void *data;
    size_t size;
    AVTXContext *plan;
    av_tx_fn inverse;
} Capture;

/* Observe exactly what FFmpeg supplies to AVTX, then continue its transform. */
static void capture_inverse(AVTXContext *ctx, void *out, void *in, ptrdiff_t stride)
{
    Capture *capture = (Capture *)ctx;
    memcpy(capture->data, in, capture->size);
    capture->inverse(capture->plan, out, in, stride);
}

static int compare(int n, int seed)
{
    ATempoContext s = {0};
    size_t size = (n + 1) * sizeof(AVComplexFloat);
    AVComplexFloat expected[65], actual[65];
    int matched;
    if (yae_reset(&s, AV_SAMPLE_FMT_FLT, n * 24, 1) < 0)
        return 0;
    for (int ch = 0; ch < 2; ++ch) {
        AudioFragment *frag = &s.frag[ch];
        uint32_t state = 77 + 41 * ch + seed;
        frag->nsamples = n;
        for (int i = 0; i < n; ++i) {
            state = state * 1664525 + 1013904223;
            ((float *)frag->data)[i] = (float)((int)(state >> 8) - 8388608) * 0x1p-23f;
        }
        yae_downmix(&s, frag);
        s.r2c_fn(s.real_to_complex, frag->xdat, frag->xdat_in, sizeof(float));
    }
    s.nfrag = 1;
    s.tempo = 1;
    Capture capture = {expected, size, s.complex_to_real, s.c2r_fn};
    s.complex_to_real = (AVTXContext *)&capture;
    s.c2r_fn = capture_inverse;
    yae_adjust_position(&s);
    s.complex_to_real = capture.plan;
    s.c2r_fn = capture.inverse;
    matched = vive_tempo_product((const uint8_t *)s.frag[0].xdat, size,
                                 (const uint8_t *)s.frag[1].xdat, size,
                                 (uint8_t *)actual, size, HAVE_BIGENDIAN) &&
              !memcmp(actual, expected, size);
    yae_release_buffers(&s);
    return matched;
}

int main(void)
{
    static const int modes[] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
    static const int windows[] = {2, 4, 8, 16, 32, 64};
    int checked = 0;
    for (unsigned m = 0; m < FF_ARRAY_ELEMS(modes); ++m) {
        if (fesetround(modes[m]))
            return 1;
        for (unsigned w = 0; w < FF_ARRAY_ELEMS(windows); ++w)
            for (int seed = 0; seed < 5; ++seed) {
                if (!compare(windows[w], seed)) {
                    fprintf(stderr, "atempo correlation mismatch: window=%d mode=%d seed=%d\n",
                            windows[w], modes[m], seed);
                    return 1;
                }
                ++checked;
            }
    }
    printf("atempo: %d bit-identical AVTX input spectra across four rounding modes\n", checked);
    return 0;
}
