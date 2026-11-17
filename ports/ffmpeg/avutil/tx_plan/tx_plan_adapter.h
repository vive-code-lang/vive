/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "tx_plan_vive.h"

static int tx_match(const FFTXCodelet *cd, int type, int inv, uint64_t req,
                    int cpu, int len, int decomposition, int *prio, int *product, int *rest)
{
    uint64_t accepted, rank, selected, leftover;
    av_assert0(vive_tx_plan_candidate((const uint8_t *)cd->factors, sizeof(cd->factors),
                                     HAVE_BIGENDIAN, decomposition, type, cd->type, inv, req,
                                     cd->flags, (unsigned)cpu, (unsigned)cd->cpu_flags,
                                     (unsigned)cd->prio, len, cd->min_len, (unsigned)cd->max_len,
                                     cd->nb_factors, &accepted, &rank, &selected, &leftover));
    *prio = (int32_t)rank;
    *product = selected;
    *rest = leftover;
    return (int)accepted;
}
