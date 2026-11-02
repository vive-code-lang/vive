/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vp6_range_tree(uint64_t context, uint64_t run, uint64_t row, uint64_t *value)
{
    VP56Context *s = (VP56Context *)(uintptr_t)context;
    const uint8_t *model = (const uint8_t *)s->modelp;
    size_t base = run ? offsetof(VP56Model, coeff_runv) : offsetof(VP56Model, coeff_dccv);
    *value = vp56_rac_get_tree(s->ccp, run ? vp6_pcr_tree : ff_vp56_pc_tree, model + base + row);
    return true;
}

bool ff_vp6_range_neighbors(uint64_t context, uint64_t block,
                            uint64_t *left, uint64_t *above)
{
    VP56Context *s = (VP56Context *)(uintptr_t)context;
    *left = s->left_block[ff_vp56_b6to4[block]].not_null_dc;
    *above = s->above_blocks[s->above_block_idx[block]].not_null_dc;
    return true;
}

bool ff_vp6_range_finish(uint64_t context, uint64_t block, uint64_t selector)
{
    VP56Context *s = (VP56Context *)(uintptr_t)context;
    s->left_block[ff_vp56_b6to4[block]].not_null_dc =
    s->above_blocks[s->above_block_idx[block]].not_null_dc = !!s->block_coeff[block][0];
    s->idct_selector[block] = selector;
    return true;
}
