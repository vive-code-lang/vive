/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FDCTDSP_ALTIVEC_CALL_H
#define VIVE_FDCTDSP_ALTIVEC_CALL_H

#include <fenv.h>
#include "fdct_vive.h"

static inline bool fdct_altivec_transform(int16_t *block, uint64_t big)
{
    uint8_t scratch[64 * sizeof(float)];
    return vive_fdct_altivec((uint8_t *)block, 64 * sizeof(*block),
                             scratch, sizeof(scratch), big);
}

static inline bool fdct_altivec_checked(int16_t *block, uint64_t big)
{
#if defined(__VSX__)
    /* VSX arithmetic observes the caller's rounding mode and raises flags. */
    return fdct_altivec_transform(block, big);
#else
    /* Classic VMX always rounds to nearest and leaves the scalar FPSCR alone. */
    fenv_t caller;
    if (feholdexcept(&caller))
        return false;
    bool ok = !fesetround(FE_TONEAREST) && fdct_altivec_transform(block, big);
    return !fesetenv(&caller) && ok;
#endif
}

#endif
