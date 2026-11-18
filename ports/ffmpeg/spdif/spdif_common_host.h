/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_spdif.h"

void ff_spdif_bswap_buf16(uint16_t *dst, const uint16_t *src, int w)
{
    uintptr_t d = (uintptr_t)dst, s = (uintptr_t)src;
    size_t bytes, gap;
    if (w <= 0)
        return;
    bytes = (size_t)w * 2;
    gap = d > s ? d - s : s - d;
    if (gap < bytes) {
        uintptr_t base = d < s ? d : s;
        vive_spdif_swap_within((uint8_t *)base, bytes + gap, s - base, d - base, w);
    } else {
        vive_spdif_swap((const uint8_t *)src, bytes, (uint8_t *)dst, bytes, w);
    }
}
