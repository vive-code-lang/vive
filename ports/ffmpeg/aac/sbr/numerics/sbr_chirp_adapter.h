/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_aac_sbr_numerics.h>

static void sbr_chirp(SpectralBandReplication *sbr, SBRData *ch_data)
{
    vive_aac_sbr_chirp((const uint8_t *)ch_data->bs_invf_mode, sizeof(ch_data->bs_invf_mode),
                       (uint8_t *)ch_data->bw_array, sizeof(ch_data->bw_array),
                       sbr->n_q, USE_FIXED, HAVE_BIGENDIAN);
}
