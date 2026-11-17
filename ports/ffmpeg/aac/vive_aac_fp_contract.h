/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_FP_CONTRACT_H
#define VIVE_AAC_FP_CONTRACT_H
/* The original C expression can contract on targets with FMA instructions.
 * Observe the compilation of this same translation unit once and restore its
 * floating environment. A build without that ISA needs no probe. */
#if !USE_FIXED && (defined(__FMA__) || defined(__ARM_FEATURE_FMA) || defined(__aarch64__))
#include <fenv.h>
#include "libavutil/thread.h"
static AVOnce vive_aac_contract_once = AV_ONCE_INIT;
static int vive_aac_contract = -1;
static void vive_aac_detect_contract(void)
{
    static const volatile float a = 0x1.000002p0f, b = 0x1.fffffcp-1f, c = -1.0f;
    fenv_t saved;
    if (feholdexcept(&saved)==0) {
        if (fesetround(FE_TONEAREST)==0) {
            volatile float result=c+a*b;
            vive_aac_contract=result!=0.0f;
        }
        fesetenv(&saved);
    }
}
static int vive_aac_fp_contract(void)
{
    ff_thread_once(&vive_aac_contract_once,vive_aac_detect_contract);
    return vive_aac_contract;
}
#else
static int vive_aac_fp_contract(void)
{
    return 0;
}
#endif
#endif
