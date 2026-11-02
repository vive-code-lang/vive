/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vp6_refresh_order(uint64_t context)
{
    vp6_coeff_order_table_init((VP56Context *)(uintptr_t)context);
    return true;
}

bool ff_vp6_huff_dc(uint64_t context, uint64_t plane, uint64_t *status)
{
    VP56Context *s = (VP56Context *)(uintptr_t)context;
    *status = vp6_build_huff_tree(s, s->modelp->coeff_dccv[plane],
                                  vp6_huff_coeff_map, 12, AC_DC_HUFF_BITS, &s->dccv_vlc[plane]);
    return true;
}

bool ff_vp6_huff_run(uint64_t context, uint64_t plane, uint64_t *status)
{
    VP56Context *s = (VP56Context *)(uintptr_t)context;
    *status = vp6_build_huff_tree(s, s->modelp->coeff_runv[plane],
                                  vp6_huff_run_map, 9, RUN_HUFF_BITS, &s->runv_vlc[plane]);
    return true;
}

bool ff_vp6_huff_ac(uint64_t context, uint64_t plane, uint64_t kind, uint64_t group, uint64_t *status)
{
    VP56Context *s = (VP56Context *)(uintptr_t)context;
    *status = vp6_build_huff_tree(s, s->modelp->coeff_ract[plane][kind][group],
                                  vp6_huff_coeff_map, 12, AC_DC_HUFF_BITS, &s->ract_vlc[plane][kind][group]);
    return true;
}
