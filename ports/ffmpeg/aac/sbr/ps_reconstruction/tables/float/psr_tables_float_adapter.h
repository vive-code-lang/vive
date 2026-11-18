/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_aac_ps_tables_float.h"
#include "libavutil/avassert.h"

static av_cold void psr_init_tables(void)
{
#define PSR_DEST(array) (uint8_t *)(array), sizeof(array)
#define PSR_PROTO(array) (const uint8_t *)(array), sizeof(array)
    av_assert0(vive_aac_ps_tables_float(PSR_DEST(pd_re_smooth), PSR_DEST(pd_im_smooth),
        PSR_DEST(HA), PSR_DEST(HB), PSR_DEST(Q_fract_allpass), PSR_DEST(phi_fract),
        PSR_DEST(f20_0_8), PSR_DEST(f34_0_12), PSR_DEST(f34_1_8), PSR_DEST(f34_2_4),
        PSR_PROTO(g0_Q8), PSR_PROTO(g0_Q12), PSR_PROTO(g1_Q8), PSR_PROTO(g2_Q4), HAVE_BIGENDIAN));
#undef PSR_DEST
#undef PSR_PROTO
}
