/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vorbisdsp_checked.h"
#include "vorbis_span.h"
#include "libavutil/avassert.h"

static void vorbis_checked_inverse_coupling(float *mag, float *ang, ptrdiff_t count)
{
    av_assert0(vive_vorbis_couple(VORBIS_WRITE(mag, count), VORBIS_WRITE(ang, count),
                                  count, 1, HAVE_BIGENDIAN));
}

av_cold void ff_vorbisdsp_init(VorbisDSPContext *dsp)
{
    dsp->vorbis_inverse_coupling = vorbis_checked_inverse_coupling;
}
