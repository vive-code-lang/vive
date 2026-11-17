/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_h261_filter.h"

void ff_h261_loop_filter(MpegEncContext *s)
{
    ptrdiff_t dy = s->linesize, dc = s->uvlinesize;
    size_t y0 = dy < 0 ? (size_t)(-dy) * 15 : 0;
    size_t c0 = dc < 0 ? (size_t)(-dc) * 7 : 0;
    size_t yn = FFABS(dy) * 15 + 16, cn = FFABS(dc) * 7 + 8;
    uint8_t scratch[8 * 8 * 2];
    uint8_t *y = s->dest[0], *cb = s->dest[1], *cr = s->dest[2];
    if (s->mtype & MB_TYPE_H261_FIL)
        vive_h261_filter_macroblock(y - y0, yn, cb - c0, cn, cr - c0, cn, scratch, sizeof(scratch),
                                    y0, (uint64_t)dy, c0, (uint64_t)dc);
}
