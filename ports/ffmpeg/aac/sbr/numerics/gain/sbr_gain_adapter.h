/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_aac_sbr_gain.h"
#include "libavutil/avassert.h"

static void sbr_gain_calc(SpectralBandReplication *sbr, SBRData *ch_data, const int e_a[2])
{
#define GAIN_SOURCE(array) (const uint8_t *)(array), sizeof(array)
#define GAIN_TARGET(array) (uint8_t *)(array), sizeof(array)
#if USE_FIXED
#define GAIN_WORKER vive_aac_sbr_gain_fixed
#define GAIN_ROOTS GAIN_SOURCE(av_sqrttbl_sf)
#else
#define GAIN_WORKER vive_aac_sbr_gain_float
#define GAIN_ROOTS NULL, 0
#endif
    av_assert0(GAIN_WORKER(GAIN_SOURCE(sbr->e_origmapped), GAIN_SOURCE(sbr->e_curr),
        GAIN_SOURCE(sbr->q_mapped), GAIN_SOURCE(sbr->s_mapped), GAIN_SOURCE(ch_data->s_indexmapped),
        GAIN_SOURCE(sbr->f_tablelim), GAIN_ROOTS,
        GAIN_TARGET(sbr->gain), GAIN_TARGET(sbr->q_m), GAIN_TARGET(sbr->s_m),
        ch_data->bs_num_env, sbr->n_lim, sbr->kx[1], sbr->bs_limiter_gains, e_a[0], e_a[1], HAVE_BIGENDIAN));
#undef GAIN_SOURCE
#undef GAIN_TARGET
#undef GAIN_WORKER
#undef GAIN_ROOTS
}
