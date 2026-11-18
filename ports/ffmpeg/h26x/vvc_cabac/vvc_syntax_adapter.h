/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_CABAC_SYNTAX_ADAPTER_H
#define VIVE_VVC_CABAC_SYNTAX_ADAPTER_H
#include <vive_vvc_cabac.h>

bool ff_vcb_restart(uint64_t local, uint64_t *valid)
{
    VVCLocalContext *lc = (VVCLocalContext *)(uintptr_t)local;
    *valid = skip_bytes(&lc->ep->cc, 0) != NULL;
    return true;
}
bool ff_vcb_reset_rice(uint64_t local)
{
    VVCLocalContext *lc = (VVCLocalContext *)(uintptr_t)local;
    const VVCSPS *s = lc->fc->ps.sps;
    ff_vvc_ep_init_stat_coeff(lc->ep, s->bit_depth, s->r->sps_persistent_rice_adaptation_enabled_flag);
    return true;
}
bool ff_vcb_alf(uint64_t local, uint64_t x, uint64_t y, uint64_t component, uint64_t cc, uint64_t *v)
{
    const VVCLocalContext *lc = (const VVCLocalContext *)(uintptr_t)local;
    const VVCFrameContext *fc = lc->fc;
    const ALFParams *alf = &CTB(fc->tab.alf, x, y);
    *v = cc ? alf->ctb_cc_idc[component] : alf->ctb_flag[component];
    return true;
}
bool ff_vcb_grid(uint64_t local, uint64_t *pitch, uint64_t *ctb_log, uint64_t *min_log, uint64_t *left, uint64_t *top)
{
    const VVCLocalContext *lc = (const VVCLocalContext *)(uintptr_t)local;
    *pitch = lc->fc->ps.pps->min_cb_width;
    *ctb_log = lc->fc->ps.sps->ctb_log2_size_y; *min_log = lc->fc->ps.sps->min_cb_log2_size_y;
    *left = lc->ctb_left_flag; *top = lc->ctb_up_flag;
    return true;
}
bool ff_vcb_tables(uint64_t local, uint64_t ch, uint64_t *height, uint64_t *width, uint64_t *depth, uint64_t *mode)
{
    const VVCLocalContext *lc = (const VVCLocalContext *)(uintptr_t)local;
    const VVCFrameContext *fc = lc->fc;
    *height = (uintptr_t)fc->tab.cb_height[ch]; *width = (uintptr_t)fc->tab.cb_width[ch];
    *depth = (uintptr_t)fc->tab.cqt_depth[ch]; *mode = (uintptr_t)fc->tab.cpm[ch];
    return true;
}
bool ff_vcb_byte(uint64_t storage, uint64_t index, uint64_t *value)
{ *value = ((const uint8_t *)(uintptr_t)storage)[index]; return true; }

#define VCB_JOB ((uintptr_t)lc)
#define VCB_READ(name, ...) do { \
    uint64_t value; \
    av_assert0(vive_vcb_##name(__VA_ARGS__, &value)); \
    return value; \
} while (0)
#endif
