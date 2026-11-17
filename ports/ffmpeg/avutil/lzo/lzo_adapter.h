/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "overlap_view.h"
#include "vive_lzo.h"

int av_lzo1x_decode(void *out, int *outlen, const void *in, int *inlen)
{
    int nr = *inlen, nw = *outlen;
    int active = nr > 0 && nw > 0;
    size_t readable = active ? (size_t)nr + AV_LZO_INPUT_PADDING : 0;
    size_t writable = active ? (size_t)nw + AV_LZO_OUTPUT_PADDING : 0;
    FFViveOverlapView v = ff_vive_overlap_view(in, readable, out, writable);
    uint64_t left, room, status;
    av_assert0(vive_lzo_decode(v.prefix, v.before, v.suffix, v.after, out, writable, v.middle, v.shared,
                               (uint32_t)nr, (uint32_t)nw, &left, &room, &status));
    *inlen = (int)left;
    *outlen = (int)room;
    return (int)status;
}
