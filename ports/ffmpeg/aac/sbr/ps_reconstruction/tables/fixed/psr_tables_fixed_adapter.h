/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_aac_ps_tables_fixed.h>
#include "libavutil/avassert.h"

#define PS_FIXED_BUFFER(array) (uint8_t *)(array), sizeof(array)
static void psr_init_tables(void)
{
    av_assert0(vive_aac_ps_tables_fixed_smooth(PS_FIXED_BUFFER(pd_re_smooth), PS_FIXED_BUFFER(pd_im_smooth),
                                               (const uint8_t *)av_sqrttbl_sf, sizeof(av_sqrttbl_sf), HAVE_BIGENDIAN));
    av_assert0(vive_aac_ps_tables_fixed_mix(PS_FIXED_BUFFER(HA), PS_FIXED_BUFFER(HB), HAVE_BIGENDIAN));
    av_assert0(vive_aac_ps_tables_fixed_delays(PS_FIXED_BUFFER(Q_fract_allpass), PS_FIXED_BUFFER(phi_fract),
                                               HAVE_BIGENDIAN));
    av_assert0(vive_aac_ps_tables_fixed_filter(PS_FIXED_BUFFER(f20_0_8), 0, HAVE_BIGENDIAN));
    av_assert0(vive_aac_ps_tables_fixed_filter(PS_FIXED_BUFFER(f34_0_12), 1, HAVE_BIGENDIAN));
    av_assert0(vive_aac_ps_tables_fixed_filter(PS_FIXED_BUFFER(f34_1_8), 2, HAVE_BIGENDIAN));
    av_assert0(vive_aac_ps_tables_fixed_filter(PS_FIXED_BUFFER(f34_2_4), 3, HAVE_BIGENDIAN));
}
#undef PS_FIXED_BUFFER
