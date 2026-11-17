/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVC_CABAC_INPUT_H
#define VIVE_AVC_CABAC_INPUT_H
#include "cabac_cursor.h"

/* H.264's packet splitter allocates MAX_MBPAIR_SIZE extra RBSP bytes
 * specifically for completing a macroblock before reporting an overread.
 * Preserve those real bytes (including later NAL data) and the separate
 * nominal slice end used by CABAC. Standalone readers have standard padding. */
static inline FFCabacView ff_vive_avc_cabac_input(const H264Context *h, const CABACContext *c)
{
    FFCabacView view = ff_vive_cabac_input(c);
    if (h && h->pkt.rbsp.rbsp_buffer) {
        uintptr_t base = (uintptr_t)h->pkt.rbsp.rbsp_buffer;
        uintptr_t offset = (uintptr_t)c->bytestream - base;
        size_t size = h->pkt.rbsp.rbsp_buffer_alloc_size;
        if (offset <= size)
            view.size = size - offset;
    }
    return view;
}
#endif
