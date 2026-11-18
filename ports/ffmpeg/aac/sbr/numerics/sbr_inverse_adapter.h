/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_aac_sbr_numerics.h>
#include "libavutil/mem_internal.h"

typedef struct SBRInverseInput {
    SBRDSPContext *dsp;
    const INTFLOAT (*low)[40][2];
} SBRInverseInput;

#if USE_FIXED
#define SBR_CORR ff_vive_sbr_corr_fixed
#define SBR_INVERSE vive_aac_sbr_inverse_fixed
#else
#define SBR_CORR ff_vive_sbr_corr_float
#define SBR_INVERSE vive_aac_sbr_inverse_float
#endif

bool SBR_CORR(uint64_t handle, uint64_t band, uint8_t *scratch, size_t size)
{
    SBRInverseInput *input = (void *)(uintptr_t)handle;
    input->dsp->autocorrelate(input->low[band], (AAC_FLOAT (*)[2][2])scratch);
    return true;
}

static void sbr_hf_inverse_filter(SBRDSPContext *dsp, INTFLOAT (*alpha0)[2],
                                  INTFLOAT (*alpha1)[2], const INTFLOAT X_low[32][40][2], int k0)
{
    LOCAL_ALIGNED_16(AAC_FLOAT, phi, [3], [2][2]);
    SBRInverseInput state = { dsp, X_low };
    size_t size = k0 * sizeof(*alpha0);
    SBR_INVERSE((uint8_t *)alpha0, size, (uint8_t *)alpha1, size,
                (uint8_t *)phi, 3 * sizeof(*phi), (uintptr_t)&state, k0, HAVE_BIGENDIAN);
}
#undef SBR_CORR
#undef SBR_INVERSE
