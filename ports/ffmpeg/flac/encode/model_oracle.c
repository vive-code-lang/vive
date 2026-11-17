/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Compare the pinned encoder's actual model, including the native LPC
 * dispatch it selected for this process, with one checked Surface root. */
#include "libavcodec/flacenc.c"
#include "lpc_arithmetic.h"
#include <stdbool.h>

bool vive_flac_subframe_model(uint8_t *, size_t, const uint8_t *, size_t,
                             uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                             uint8_t *, size_t, uint8_t *, size_t,
                             uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                             uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                             uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                             uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *,
                             uint64_t *, uint64_t *);

static FlacEncodeContext ref;
static unsigned comparisons, kinds[4];

static void compare(int shape, int n, int depth, int wasted, int verbatim,
                    int type, int lo, int hi, int method, int exact, int multi)
{
    int32_t samples[512], residual[512], params[256], coefs[32];
    int64_t wide[512];
    uint64_t sums[32][256], work[512 + 23056 / 8];
    uint64_t kind = 0, order = 0, shift = 0, porder = 0, bits = 0;
    uint32_t random = 923185;
    int64_t range = (INT64_C(1) << (depth - 1)) - 1;
    FlacSubframe *sub = &ref.frame.subframes[0];
    ref.frame.blocksize = n;
    ref.frame.verbatim_only = verbatim;
    sub->obits = depth;
    sub->wasted = wasted;
    sub->rc.coding_mode = depth > 16 ? 5 : 4;
    ref.options = (CompressionOptions){
        .lpc_type = type, .lpc_passes = 2, .lpc_coeff_precision = 15,
        .min_prediction_order = lo, .max_prediction_order = hi,
        .prediction_order_method = method, .min_partition_order = 0,
        .max_partition_order = 8, .exact_rice_parameters = exact,
        .multi_dim_quant = multi,
    };
    for (int i = 0; i < n; ++i) {
        random = random * UINT32_C(1664525) + UINT32_C(1013904223);
        int64_t x;
        switch (shape) {
        case 0: x = -5; break;
        case 1: x = (3 * i - n) % (range + 1); break;
        case 2: x = (i % 4 == 1 ? range : i % 4 == 3 ? -range : 0); break;
        case 3: x = ((int64_t)(int32_t)random * range) / INT64_C(2147483648); break;
        default: x = (int64_t)((sin(i / 7.0) + sin(i / 13.0)) * (range / 4)); break;
        }
        samples[i] = sub->samples[i] = (int32_t)x;
        wide[i] = ref.frame.samples_33bps[i] = x;
    }
    if (ff_lpc_init(&ref.lpc_ctx, n, hi > 0 ? hi : 1, FF_LPC_TYPE_LEVINSON) < 0)
        abort();
    const int count = encode_residual_ch(&ref, 0);
    ff_lpc_end(&ref.lpc_ctx);
    const int ok = vive_flac_subframe_model((uint8_t *)samples, 4 * n,
        (const uint8_t *)wide, depth == 33 ? 8 * n : 0,
        (uint8_t *)residual, 4 * n, (uint8_t *)params, sizeof(params),
        (uint8_t *)coefs, sizeof(coefs), (uint8_t *)sums, sizeof(sums),
        (uint8_t *)work, 23056 + 8 * n, n, depth, wasted, verbatim, type,
        2, 15, lo, hi, method, 0, 8, exact, multi, sub->rc.coding_mode,
        HAVE_BIGENDIAN, vive_lpc_arithmetic(hi), &kind, &order,
        &shift, &porder, &bits);
    int mismatch = !ok || kind != sub->type_code || bits != count;
    if (!mismatch && kind >= 8) {
        mismatch |= order != sub->order || porder != sub->rc.porder ||
            memcmp(params, sub->rc.params, sizeof(*params) << sub->rc.porder) != 0;
        if (kind >= 32)
            mismatch |= shift != sub->shift || memcmp(coefs, sub->coefs, sub->order * 4) != 0;
    }
    /* A wide constant or literal has no narrow residuals. A wide predictor's
     * warm-up samples are read from the unmodified 64-bit plane. */
    if (!mismatch && (depth != 33 || kind >= 8)) {
        size_t begin = (depth == 33) ? order : 0, end = kind == 0 ? 1 : n;
        mismatch |= memcmp(sub->residual + begin, residual + begin, (end - begin) * 4) != 0;
    }
    if (mismatch) {
        fprintf(stderr, "shape=%d n=%d depth=%d wasted=%d verbatim=%d lpc=%d "
                "orders=%d..%d method=%d exact=%d multi=%d "
                "stock=(%d,%d,%d,%d,%d) surface=(%d,%"PRIu64",%"PRIu64",%"PRIu64",%"PRIu64",%"PRIu64")\n",
                shape, n, depth, wasted, verbatim, type, lo, hi, method, exact, multi,
                sub->type_code, sub->order, sub->shift, sub->rc.porder, count,
                ok, kind, order, shift, porder, bits);
        exit(1);
    }
    ++kinds[kind == 0 ? 0 : kind == 1 ? 1 : kind < 32 ? 2 : 3];
    ++comparisons;
}

int main(void)
{
    ff_flacencdsp_init(&ref.flac_dsp);
    const int depths[] = { 8, 16, 24, 32, 33 };
    for (unsigned d = 0; d < sizeof(depths) / sizeof(*depths); ++d)
        for (int shape = 0; shape < 5; ++shape)
            for (int exact = 0; exact <= 1; ++exact) {
                int depth = depths[d];
                compare(shape, 1, depth, 0, 0, 1, 2, 4, 0, exact, 0);
                compare(shape, 4, depth, FFMIN(1, 33 - depth), 0, 1, 0, 4, 0, exact, 0);
                compare(shape, 64, depth, 0, 1, 1, 0, 4, 0, exact, 0);
                compare(shape, 79, depth, FFMIN(2, 33 - depth), 0, 1, 0, 4, 0, exact, 0);
                compare(shape, 128, depth, 0, 0, 1, 2, 4, 0, exact, 0);
                if (shape == 0) continue;
                for (int method = 0; method <= 5; ++method)
                    compare(shape, 128, depth, 0, 0, 2, 1, 8, method, exact, 0);
                compare(shape, 64, depth, FFMIN(1, 33 - depth), 0, 3, 1, 4, 3, exact, 0);
                compare(shape, 37, depth, 0, 0, 2, 2, 3, 4, exact, 1);
            }
    printf("%u planes compared: %u constant, %u verbatim, %u fixed, %u LPC\n",
           comparisons, kinds[0], kinds[1], kinds[2], kinds[3]);
}
