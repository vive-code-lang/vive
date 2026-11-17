/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "config.h"
#include <assert.h>
#include <fenv.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/cpu.h"
#include "libavutil/lls.h"

static void record(unsigned kind, unsigned cpu, unsigned round, unsigned order,
                   unsigned model, const void *payload, uint32_t size)
{
    uint32_t fields[] = {kind, cpu, round, order, model, size};
    fwrite(fields, sizeof(fields), 1, stdout);
    fwrite(payload, 1, size, stdout);
}

static uint32_t next(uint32_t *seed)
{
    *seed ^= *seed << 13;
    *seed ^= *seed >> 17;
    *seed ^= *seed << 5;
    return *seed;
}

static void observe(unsigned cpu, unsigned round, int n)
{
    _Alignas(32) double sample[MAX_VARS_ALIGN];
    LLSModel trained;
    memset(&trained, 0xa5, sizeof(trained));
    avpriv_init_lls(&trained, n);
    assert(trained.indep_count == n);
    uint32_t seed = 71 + n;
    for (int t = 0; t < n + 9; t++) {
        for (unsigned i = 0; i < MAX_VARS_ALIGN; i++)
            sample[i] = (double)(int32_t)next(&seed) * 0x1p-31;
        trained.update_lls(&trained, sample);
    }
    record(0, cpu, round, n, 0, trained.covariance, sizeof(trained.covariance));
    static const double threshold[] = {0.001, 0.0, 0x1.0cp3, 130.0};
    for (unsigned k = 0; k < 4; k++) {
        LLSModel fit = trained;
        unsigned first[] = {0, (unsigned)n / 2, (unsigned)n + 1, 0};
        for (int i = 0; i < MAX_VARS; i++) {
            fit.variance[i] = i + 0.25;
            for (int j = 0; j < MAX_VARS; j++)
                fit.coeff[i][j] = (i * 32 + j + 123) * 0x1p-19;
        }
        feclearexcept(FE_ALL_EXCEPT);
        avpriv_solve_lls(&fit, threshold[k], first[k]);
        int flags = fetestexcept(FE_ALL_EXCEPT);
        record(1, cpu, round, n, k, &flags, sizeof(flags));
        record(2, cpu, round, n, k, fit.covariance, sizeof(fit.covariance));
        record(3, cpu, round, n, k, fit.coeff, sizeof(fit.coeff));
        record(4, cpu, round, n, k, fit.variance, sizeof(fit.variance));
        double results[MAX_VARS];
        feclearexcept(FE_ALL_EXCEPT);
        for (int order = 0; order < n; order++)
            results[order] = fit.evaluate_lls(&fit, sample, order);
        flags = fetestexcept(FE_ALL_EXCEPT);
        record(5, cpu, round, n, k, results, n * sizeof(double));
        record(6, cpu, round, n, k, &flags, sizeof(flags));
    }
    /* The model and the observations can share physically live doubles. */
    for (unsigned row = 0; row < 3; row++) {
        LLSModel fit = trained;
        fit.update_lls(&fit, fit.covariance[row]);
        record(7, cpu, round, n, row, fit.covariance, sizeof(fit.covariance));
    }
}

int main(void)
{
    int native = av_get_cpu_flags();
    int modes[] = {0, native,
#if ARCH_X86
                   native & (AV_CPU_FLAG_MMX | AV_CPU_FLAG_SSE | AV_CPU_FLAG_SSE2),
                   native & ~(AV_CPU_FLAG_FMA3 | AV_CPU_FLAG_FMA4),
#endif
    };
    int rounds[] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
    int dimensions[] = {0, 1, 2, 3, 4, 5, 7, 8, 13, 19, 31, 32};
    for (unsigned mode = 0; mode < sizeof(modes)/sizeof(*modes); mode++) {
        av_force_cpu_flags(modes[mode]);
        for (unsigned round = 0; round < sizeof(rounds)/sizeof(*rounds); round++) {
            assert(fesetround(rounds[round]) == 0);
            for (unsigned i = 0; i < sizeof(dimensions)/sizeof(*dimensions); i++)
                observe(mode, round, dimensions[i]);
        }
    }
    av_force_cpu_flags(-1);
    fesetround(FE_TONEAREST);
    return ferror(stdout);
}
