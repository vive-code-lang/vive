/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "tx_plan_vive.h"

bool ff_vive_tx_catalog_entry(uint64_t group, uint64_t index, uint64_t *token)
{
    *token = (uintptr_t)codelet_list[group][index];
    return true;
}

bool ff_vive_tx_catalog_match(uint64_t token, uint64_t mode, uint64_t type,
                              uint64_t inverse, uint64_t requested, uint64_t cpu, uint64_t len,
                              uint64_t *accepted, uint64_t *priority, uint64_t *product,
                              uint64_t *remainder, uint64_t *compound)
{
    const FFTXCodelet *cd = (const FFTXCodelet *)(uintptr_t)token;
    *compound = cd->nb_factors > 1;
    return vive_tx_plan_candidate((const uint8_t *)cd->factors, sizeof(cd->factors), HAVE_BIGENDIAN,
                                  mode, type, cd->type, inverse, requested, cd->flags,
                                  cpu, (unsigned)cd->cpu_flags, (unsigned)cd->prio, len,
                                  cd->min_len, (unsigned)cd->max_len, cd->nb_factors,
                                  accepted, priority, product, remainder);
}
