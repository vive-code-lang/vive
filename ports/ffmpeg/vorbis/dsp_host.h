/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vorbisdsp_checked.h"
#include "vorbis_span.h"
#include "libavutil/avassert.h"

static void vorbis_checked_inverse_coupling(float *mag, float *ang, ptrdiff_t count)
{
    av_assert0(vive_vorbis_couple(VORBIS_WRITE(mag, count), VORBIS_WRITE(ang, count),
                                  count, 1, HAVE_BIGENDIAN));
}

// Preserve the registered arithmetic for zero magnitude. The dispatcher
// identifies the profile once, and the selected worker still runs in Vive.
#if ARCH_AARCH64
#define VORBIS_DISPATCH ff_vorbisdsp_init_aarch64
#define COUPLING_RULE 2
#elif ARCH_ARM
#define VORBIS_DISPATCH ff_vorbisdsp_init_arm
#define COUPLING_RULE 2
#elif ARCH_X86 && HAVE_X86ASM
#define VORBIS_DISPATCH ff_vorbisdsp_init_x86
#define COUPLING_RULE 3
#endif

#ifdef VORBIS_DISPATCH
static void vorbis_checked_masked_coupling(float *mag, float *ang, ptrdiff_t count)
{
    av_assert0(vive_vorbis_couple(VORBIS_WRITE(mag, count), VORBIS_WRITE(ang, count),
                                  count, COUPLING_RULE, HAVE_BIGENDIAN));
}
#endif

av_cold void ff_vorbisdsp_init(VorbisDSPContext *dsp)
{
    dsp->vorbis_inverse_coupling = vorbis_checked_inverse_coupling;
#ifdef VORBIS_DISPATCH
    VORBIS_DISPATCH(dsp);
    if (dsp->vorbis_inverse_coupling != vorbis_checked_inverse_coupling)
        dsp->vorbis_inverse_coupling = vorbis_checked_masked_coupling;
#endif
}
