/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "pinned_sbr.h"
#include <sbr_levels_adapter.h>
#include <sbr_chirp_adapter.h>
#include <sbr_inverse_adapter.h>

static unsigned diagnostics;

void av_log(void *ctx, int level, const char *fmt, ...)
{
    diagnostics++;
}

static uint32_t seed = 0x34dd8351;

static uint32_t random_word(void)
{
    seed = seed * 1664525u + 1013904223u;
    return seed;
}

static void fill_levels(SBRData *d, unsigned i)
{
    d->bs_num_env = (i / 4) % 9;
    d->bs_num_noise = (i / 3) % 3;
    d->bs_amp_res = (i / 8) & 1;
    for (unsigned e = 0; e < 9; e++) {
        d->bs_freq_res[e] = random_word() >> 31;
        for (unsigned k = 0; k < 48; k++)
            d->env_facs_q[e][k] = random_word() >> (i % 3 == 0 ? 24 : 25);
    }
    for (unsigned e = 0; e < 3; e++)
        for (unsigned k = 0; k < 5; k++)
            d->noise_facs_q[e][k] = random_word() >> 27;
    for (unsigned k = 0; k < 5; k++) {
        static const uint32_t initial[] = {0, 0x80000000, 0x3c800000, 0x3f666666,
                                           0x3e800000, 0x7fc00000, 0x7fffffff, 0x02000000};
        uint32_t bits = i & 1 ? initial[(i / 2 + k) % 8] : random_word();
        d->bs_invf_mode[0][k] = (i + k) % 4;
        d->bs_invf_mode[1][k] = (i / 4 + k) % 4;
        memcpy(&d->bw_array[k], &bits, sizeof(bits));
    }
}

/* Supply covariance matrices through the same SBRDSP callback used by the
 * decoder. Include singular matrices and branches that discard a large pole. */
static void test_correlation(const INTFLOAT x[40][2], AAC_FLOAT phi[3][2][2])
{
    memcpy(phi, x, 12 * sizeof(AAC_FLOAT));
}

static int check_inverse(unsigned trial)
{
    SBRDSPContext dsp = { .autocorrelate = test_correlation };
    INTFLOAT low[32][40][2], ref[2][64][2], candidate[2][64][2];
    unsigned count = trial % 33;
    for (unsigned k = 0; k < count; k++) {
        AAC_FLOAT phi[12];
        for (unsigned i = 0; i < 12; i++) {
            int n = ((int)(random_word() >> 16) - 32768);
            if (trial % 7 == 0 || (i == 4 && trial % 5 == 0)) n = 0;
#if USE_FIXED
            phi[i] = av_int2sf(n, 6 + i % 3);
#else
            phi[i] = n / (float)(64 << (i % 3));
#endif
        }
        memcpy(low[k], phi, sizeof(phi));
    }
    memset(ref, 0xa6, sizeof(ref));
    memcpy(candidate, ref, sizeof(ref));
    reference_hf_inverse_filter(&dsp, ref[0], ref[1], low, count);
    sbr_hf_inverse_filter(&dsp, candidate[0], candidate[1], low, count);
    if (memcmp(candidate, ref, sizeof(ref))) {
        for (int a = 0; a < 2; a++) for (unsigned k = 0; k < count; k++)
            for (int c = 0; c < 2; c++) {
                uint32_t x, y;
                memcpy(&x, &ref[a][k][c], sizeof(x));
                memcpy(&y, &candidate[a][k][c], sizeof(y));
                if (x != y) {
                    fprintf(stderr, "case %u coefficient %d/%u/%d: ref=%08x candidate=%08x\n", trial, a, k, c, x, y);
                    return 1;
                }
            }
    }
    return 0;
}

int main(void)
{
    SpectralBandReplication *ref = malloc(sizeof(*ref)), *candidate = malloc(sizeof(*candidate));
    for (unsigned i = 0; i < 192; i++) {
        if (check_inverse(i)) return 1;
        unsigned id = (i & 1) ? TYPE_CPE : TYPE_SCE;
        memset(ref, 0x5a, sizeof(*ref));
        ref->bs_coupling = (i / 2) & 1;
        ref->n[0] = (i % 25);
        ref->n[1] = (i % 49);
        ref->n_q = i % 6;
        fill_levels(&ref->data[0], i);
        fill_levels(&ref->data[1], i + 5);
        memcpy(candidate, ref, sizeof(*ref));
        diagnostics = 0;
        reference_dequant(ref, id);
        unsigned expected = diagnostics;
        diagnostics = 0;
        sbr_dequant(candidate, id);
        if (diagnostics != expected || memcmp(candidate, ref, sizeof(*ref))) {
            fprintf(stderr, "case %u: %u vs %u dequant diagnostics\n", i, diagnostics, expected);
            for (size_t k = 0; k < sizeof(*ref); k++)
                if (((uint8_t *)ref)[k] != ((uint8_t *)candidate)[k]) {
                    fprintf(stderr, "offset %zu: ref=%02x candidate=%02x\n", k, ((uint8_t *)ref)[k], ((uint8_t *)candidate)[k]);
                    break;
                }
            return 1;
        }
        for (unsigned ch = 0; ch < 2; ch++) {
            reference_chirp(ref, &ref->data[ch]);
            sbr_chirp(candidate, &candidate->data[ch]);
        }
        if (memcmp(candidate, ref, sizeof(*ref))) {
            fprintf(stderr, "case %u: bandwidth history differs\n", i);
            return 1;
        }
    }
    printf("192 %s channel configurations: envelope, noise, diagnostics, chirp history and both prediction poles match\n",
           USE_FIXED ? "fixed" : "floating-point");
    free(ref);
    free(candidate);
    return 0;
}
