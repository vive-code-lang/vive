/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "sao_callbacks.h"

VIVE_SAO_DEPTH(8)
VIVE_SAO_DEPTH(10)
VIVE_SAO_DEPTH(12)
#undef VIVE_SAO_DEPTH
#undef VIVE_SAO_RESTORE

#define VIVE_VVC_SAO_DEPTH(D) \
    for (int i = 0; i < FF_ARRAY_ELEMS(sao->band_filter); i++) \
        sao->band_filter[i] = vive_sao_band_##D; \
    for (int i = 0; i < FF_ARRAY_ELEMS(sao->edge_filter); i++) \
        sao->edge_filter[i] = vive_sao_edge_##D; \
    sao->edge_restore[0] = vive_sao_restore_##D##_0; \
    sao->edge_restore[1] = vive_sao_restore_##D##_1;

static void ff_vive_vvc_sao_init(VVCSAODSPContext *sao, int depth)
{
    switch (depth) {
    case 10: VIVE_VVC_SAO_DEPTH(10) break;
    case 12: VIVE_VVC_SAO_DEPTH(12) break;
    default: VIVE_VVC_SAO_DEPTH(8) break;
    }
}
#undef VIVE_VVC_SAO_DEPTH
