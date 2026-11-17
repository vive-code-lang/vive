/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Keep the native reference and the checked provider in one executable. */
#define normalize_coeffs reference_normalize
#define convert_zp2tf reference_transfer
#define decompose_zp2biquads reference_sections
#define convert_serial2parallel reference_parallel
#include "libavfilter/af_aiir.c"
#undef normalize_coeffs
#undef convert_zp2tf
#undef decompose_zp2biquads
#undef convert_serial2parallel
#include "decompose_adapter.h"

enum { PAIRS = 6, ROOTS = 2 * PAIRS + 1 };
enum Method { TRANSFER, SERIAL, PARALLEL };
enum Shape { REAL, ZERO_NUMERATOR, CONJUGATES, MISSING_CONJUGATE, REPEATED };

typedef struct DesignResult {
    int status, counts[2];
    double poles[2 * ROOTS], zeros[2 * ROOTS], fir;
    BiquadContext sections[PAIRS + 1];
} DesignResult;

static int roots(DesignResult *r, enum Shape shape)
{
    /* A real pole leaves a signed zero in the constant section coefficient. */
    if (shape == REAL || shape == ZERO_NUMERATOR) {
        r->poles[0] = .7;
        r->zeros[0] = shape == REAL ? .3 : 0.;
        return 1;
    }
    /* Thirteen roots exercise the ordered reduction in LU substitution. */
    for (int i = 0; i < PAIRS; i++) {
        double p = shape == REPEATED ? .65 : (i + .37) / 9;
        double z = shape == REPEATED ? -.32 : (.24 - i) / 13;
        double pi = shape == REPEATED ? .25 : (i + .83) / 22;
        double zi = shape == REPEATED ? .125 : (i + .47) / 30;
        r->poles[4*i] = r->poles[4*i+2] = p;
        r->poles[4*i+1] = pi;
        r->poles[4*i+3] = -pi;
        r->zeros[4*i] = r->zeros[4*i+2] = z;
        r->zeros[4*i+1] = zi;
        r->zeros[4*i+3] = -zi;
    }
    if (shape == MISSING_CONJUGATE)
        r->poles[3] += .01;
    r->poles[4*PAIRS] = .17;
    r->zeros[4*PAIRS] = -.41;
    return ROOTS;
}

static void design(DesignResult *r, enum Shape shape, enum Method method, int norm, int checked)
{
    const int n = roots(r, shape);
    IIRChannel channel = { .nb_ab = { n, n }, .ab = { r->poles, r->zeros }, .g = -.75 };
    AudioIIRContext config = { .normalize = norm, .iir = &channel };
    AVFilterContext ctx = { .priv = &config };
    if (method == TRANSFER) {
        r->status = checked ? convert_zp2tf(&ctx, 1) : reference_transfer(&ctx, 1);
    } else {
        r->status = checked ? decompose_zp2biquads(&ctx, 1) : reference_sections(&ctx, 1);
        if (r->status >= 0 && method == PARALLEL)
            r->status = checked ? convert_serial2parallel(&ctx, 1) : reference_parallel(&ctx, 1);
        if (channel.biquads)
            memcpy(r->sections, channel.biquads, ((n + 1) / 2) * sizeof(*r->sections));
        av_free(channel.biquads);
    }
    r->fir = channel.fir;
    memcpy(r->counts, channel.nb_ab, sizeof(r->counts));
}

int main(void)
{
    av_log_set_level(AV_LOG_QUIET);
    int designs = 0, refusals = 0;
    for (enum Shape shape = REAL; shape <= REPEATED; shape++) {
        for (enum Method method = TRANSFER; method <= PARALLEL; method++) {
            for (int norm = 0; norm <= 1; norm++) {
                DesignResult reference = {0}, checked = {0};
                design(&reference, shape, method, norm, 0);
                design(&checked, shape, method, norm, 1);
                if (reference.status != checked.status || memcmp(reference.counts, checked.counts, sizeof(reference.counts)) ||
                    memcmp(reference.poles, checked.poles, sizeof(reference.poles)) ||
                    memcmp(reference.zeros, checked.zeros, sizeof(reference.zeros)) ||
                    memcmp(reference.sections, checked.sections, sizeof(reference.sections)) ||
                    memcmp(&reference.fir, &checked.fir, sizeof(reference.fir))) {
                    fprintf(stderr, "coefficient mismatch at shape=%d method=%d normalize=%d\n", shape, method, norm);
                    return 1;
                }
                designs++;
                refusals += reference.status < 0;
            }
        }
    }
    printf("%d identical designs including %d matching refusals\n", designs, refusals);
    return 0;
}
