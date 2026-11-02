/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vp6_huff_read_code(uint64_t context, uint64_t plane, uint64_t kind,
                           uint64_t group, uint64_t index, uint64_t *code)
{
    VP56Context *s = (VP56Context *)(uintptr_t)context;
    const VLC *vlc = index ? &s->ract_vlc[plane][kind][group] : &s->dccv_vlc[plane];
    if (get_bits_left(&s->gb) <= 0) {
        *code = 0;
        return false;
    }
    *code = get_vlc2(&s->gb, vlc->table, AC_DC_HUFF_BITS, 2);
    return true;
}

bool ff_vp6_huff_read_run(uint64_t context, uint64_t band, uint64_t *code)
{
    VP56Context *s = (VP56Context *)(uintptr_t)context;
    *code = get_vlc2(&s->gb, s->runv_vlc[band].table, RUN_HUFF_BITS, 1);
    return true;
}

bool ff_vp6_huff_read_bit(uint64_t context, uint64_t *value)
{
    VP56Context *s = (VP56Context *)(uintptr_t)context;
    *value = get_bits1(&s->gb);
    return true;
}

bool ff_vp6_huff_read_bits(uint64_t context, uint64_t width, uint64_t *value)
{
    VP56Context *s = (VP56Context *)(uintptr_t)context;
    *value = get_bits(&s->gb, width);
    return true;
}

bool ff_vp6_huff_store_level(uint64_t context, uint64_t block, uint64_t index,
                             uint64_t position, uint64_t level)
{
    VP56Context *s = (VP56Context *)(uintptr_t)context;
    int value = (int32_t)level;
    if (index)
        value *= s->dequant_ac;
    s->block_coeff[block][position] = value;
    return true;
}
