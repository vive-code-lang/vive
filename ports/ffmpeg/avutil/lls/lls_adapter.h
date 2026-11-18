/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdatomic.h>
#include "libavutil/avassert.h"
#include "libavutil/cpu.h"
#include "overlap_view.h"
#include "vive_lls.h"
#ifndef VIVE_LPC_BUILD_MODE
#include "lpc_rounding.h"
#endif
#if ARCH_X86
#include "libavutil/x86/cpu.h"
#elif ARCH_RISCV
#include "libavutil/riscv/cpu.h"
#endif

static unsigned lls_build_mode(void)
{
#ifdef VIVE_LPC_BUILD_MODE
    unsigned flags = VIVE_LPC_BUILD_MODE;
#else
    static atomic_uint cache;
    unsigned stored = atomic_load_explicit(&cache, memory_order_relaxed);
    if (!stored) {
        stored = 1 + vive_lpc_build_mode();
        atomic_store_explicit(&cache, stored, memory_order_relaxed);
    }
    unsigned flags = stored - 1;
#endif
    return ((flags >> 3) & 1) | ((flags >> 16) << 8);
}

static void lls_update_model(LLSModel *m, const double *var, unsigned shape)
{
    uint64_t temp[MAX_VARS_ALIGN];
    unsigned count = m->indep_count + 1;
    unsigned source = shape >= 1 && shape <= 3 ? FFALIGN(count, 4) : count;
    unsigned fused = shape == 0 ? lls_build_mode() & 1 : shape == 3;
    uint8_t *covariance = (uint8_t *)m->covariance;
    FFViveOverlapView input = ff_vive_overlap_view((const uint8_t *)var, source * sizeof(*var),
                                                   covariance, sizeof(m->covariance));
    av_assert0(vive_lls_update(input.prefix, input.before, input.suffix, input.after,
                               covariance, sizeof(m->covariance), (uint8_t *)temp, sizeof(temp),
                               input.middle, input.shared, m->indep_count, sizeof(m->covariance[0]),
                               HAVE_BIGENDIAN, shape, fused));
}
#define UPDATE(which, mode) \
    static void lls_update_##which(LLSModel *m, const double *v) { lls_update_model(m, v, mode); }
UPDATE(portable, 0) UPDATE(pairs, 1) UPDATE(quads, 2) UPDATE(fused, 3) UPDATE(vector, 4)
#undef UPDATE

static double lls_evaluate_model(LLSModel *m, const double *params, int order, unsigned shape)
{
    unsigned n = order + 1;
    size_t bytes = (shape == 1 ? FFMAX(n, 4) : n) * sizeof(double);
    uint64_t bits;
    double result;
    av_assert0(vive_lls_predict((const uint8_t *)m->coeff[order], bytes, (const uint8_t *)params, bytes,
                                n, shape, shape == 0 ? lls_build_mode() : 0, HAVE_BIGENDIAN, &bits));
    memcpy(&result, &bits, sizeof(result));
    return result;
}
#define EVALUATE(which, mode) \
    static double lls_eval_##which(LLSModel *m, const double *v, int o) { return lls_evaluate_model(m,v,o,mode); }
EVALUATE(portable, 0) EVALUATE(pairs, 1) EVALUATE(vector, 2)
#undef EVALUATE

av_cold void avpriv_init_lls(LLSModel *m, int count)
{
    static void (*const updates[])(LLSModel *,const double *) = {
        lls_update_portable, lls_update_pairs, lls_update_quads, lls_update_fused, lls_update_vector,
    };
    static double (*const evaluations[])(LLSModel *,const double *,int) = {
        lls_eval_portable, lls_eval_pairs, lls_eval_vector,
    };
    unsigned sse = 0, avx = 0, fma = 0, rvv = 0;
#if ARCH_X86 && HAVE_X86ASM
    int flags = av_get_cpu_flags();
    sse = !!EXTERNAL_SSE2(flags);
    avx = !!EXTERNAL_AVX_FAST(flags);
    fma = !!EXTERNAL_FMA3_FAST(flags);
#elif ARCH_RISCV && HAVE_RVV
    int flags = av_get_cpu_flags();
    if ((flags & AV_CPU_FLAG_RVB) && (flags & AV_CPU_FLAG_RVV_F64)) rvv = ff_get_rv_vlenb();
#endif
    uint64_t update, evaluate;
    av_assert0(vive_lls_setup((uint8_t *)m, sizeof(*m), count, sse, avx, fma, rvv, &update, &evaluate));
    m->indep_count = count;
    m->update_lls = updates[update];
    m->evaluate_lls = evaluations[evaluate];
}
void avpriv_solve_lls(LLSModel *m, double threshold, unsigned short min_order)
{
    uint64_t bits;
    memcpy(&bits, &threshold, sizeof(bits));
    av_assert0(vive_lls_factorize((uint8_t *)m, sizeof(*m), m->indep_count, lls_build_mode(),
                  offsetof(LLSModel, covariance), sizeof(m->covariance[0]),
                  offsetof(LLSModel, coeff), sizeof(m->coeff[0]), offsetof(LLSModel, variance),
                  bits, min_order, HAVE_BIGENDIAN));
}
