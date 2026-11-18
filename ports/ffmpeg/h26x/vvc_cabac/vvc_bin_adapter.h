/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_CABAC_BIN_ADAPTER_H
#define VIVE_VVC_CABAC_BIN_ADAPTER_H
#include <vvc_bin_abi.h>

/* The installed arithmetic engine owns its range, cursor and adaptive state.
 * These projections are shared by every VVC syntax module in this TU. */
bool ff_vcb_stream(uint64_t local, uint64_t *stream)
{
    VVCLocalContext *lc = (VVCLocalContext *)(uintptr_t)local;
    *stream = (uintptr_t)&lc->ep->cc;
    return true;
}
bool ff_vcb_decision(uint64_t local, uint64_t index, uint64_t *value)
{
    VVCLocalContext *lc = (VVCLocalContext *)(uintptr_t)local;
    *value = GET_CABAC(index);
    return true;
}
bool ff_vcb_bypass(uint64_t stream, uint64_t *value)
{
    *value = get_cabac_bypass((CABACContext *)(uintptr_t)stream);
    return true;
}
bool ff_vcb_terminate(uint64_t stream, uint64_t *value)
{
    *value = get_cabac_terminate((CABACContext *)(uintptr_t)stream);
    return true;
}
#endif
