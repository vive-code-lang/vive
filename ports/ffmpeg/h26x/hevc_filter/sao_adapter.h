/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "sao_callbacks.h"
#include "deblock_adapter.h"

VIVE_SAO_DEPTH(8)
VIVE_SAO_DEPTH(9)
VIVE_SAO_DEPTH(10)
VIVE_SAO_DEPTH(12)
#undef VIVE_SAO_DEPTH
#undef VIVE_SAO_RESTORE

#define VIVE_SAO_INSTALL(D) \
    for (int i = 0; i < 5; i++) { \
        dsp->sao_band_filter[i] = vive_sao_band_##D; \
        dsp->sao_edge_filter[i] = vive_sao_edge_##D; \
    } \
    dsp->sao_edge_restore[0] = vive_sao_restore_##D##_0; \
    dsp->sao_edge_restore[1] = vive_sao_restore_##D##_1;

static void ff_vive_hevc_filter_init(HEVCDSPContext *dsp, int depth)
{
    switch (depth) {
    case 9:  VIVE_SAO_INSTALL(9) break;
    case 10: VIVE_SAO_INSTALL(10) break;
    case 12: VIVE_SAO_INSTALL(12) break;
    default: VIVE_SAO_INSTALL(8) break;
    }
    ff_vive_hevc_deblock_init(dsp, depth);
}

#undef VIVE_SAO_INSTALL
