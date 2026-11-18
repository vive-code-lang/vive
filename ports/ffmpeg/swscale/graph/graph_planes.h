/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWSCALE_GRAPH_PLANES_H
#define VIVE_SWSCALE_GRAPH_PLANES_H
#include <vive_swscale_graph.h>
#include "libavutil/avassert.h"

/* AVFrame rows are addressed from logical row zero. Rebase each view to the
 * lowest addressed row before lending it to the checked worker. */
static inline void sws_graph_transfer(const uint8_t *src, int ss, uint8_t *dst, int ds,
                                      size_t bytes, int lines, int opaque)
{
    if (!lines || !bytes) return;
    ptrdiff_t s = (ptrdiff_t)(lines - 1) * ss, d = (ptrdiff_t)(lines - 1) * ds;
    size_t n = bytes + (s < 0 ? -s : s), m = bytes + (d < 0 ? -d : d);
    bool same = src == dst && ss == ds;
    av_assert0(vive_sws_graph_transfer(same ? NULL : src + FFMIN(s, 0), same ? 0 : n,
                                      dst + FFMIN(d, 0), m, -FFMIN(s, 0), ss,
                                      -FFMIN(d, 0), ds, bytes, lines, opaque));
}

static inline size_t sws_graph_pitch(int step)
{
    return step < 0 ? -(int64_t)step : step;
}
#endif
