/* SPDX-License-Identifier: LGPL-2.1-or-later */
static av_always_inline void FUNC(ref_filter)(const pixel *left, const pixel *top, pixel *filtered_left,
        pixel *filtered_top, int left_size, int top_size, int keep_last)
{
    const int unit = sizeof(pixel);
    av_assert0(vive_vvc_intra_filter_edges((const uint8_t *)(left - 1), (left_size + 2 - keep_last) * unit,
        (const uint8_t *)(top - 1), (top_size + 2 - keep_last) * unit,
        (uint8_t *)(filtered_left - 1), (left_size + 1) * unit,
        (uint8_t *)(filtered_top - 1), (top_size + 1) * unit,
        left_size, top_size, keep_last, BIT_DEPTH, HAVE_BIGENDIAN));
}
