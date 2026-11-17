/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWS_SPLIT_VIEW_H
#define VIVE_SWS_SPLIT_VIEW_H
#include "overlap_view.h"

typedef struct FFViveWriteSpan { uint8_t *data; size_t len; } FFViveWriteSpan;
typedef struct FFViveSplitView {
    FFViveOverlapView first, second;
    FFViveWriteSpan output[2];
    size_t offset[2];
    unsigned region[2];
} FFViveSplitView;

/* Split the input at both writable ranges. Overlapping outputs share one
 * writable interval and get a separate offset for each channel. */
static inline FFViveSplitView ff_vive_split_view(const uint8_t *src, size_t size,
                                                 FFViveWriteSpan a, FFViveWriteSpan b)
{
    unsigned hi = (uintptr_t)a.data <= (uintptr_t)b.data ? 1 : 0;
    FFViveWriteSpan low = hi ? a : b, high = hi ? b : a;
    uintptr_t delta = (uintptr_t)high.data - (uintptr_t)low.data;
    FFViveSplitView view = { .output = {low, high} };
    if (delta < low.len) {
        view.output[0].len = FFMAX(low.len, delta + high.len);
        view.output[1] = (FFViveWriteSpan){0};
        view.offset[hi] = delta;
    } else {
        view.region[hi] = 1;
    }
    view.first = ff_vive_overlap_view(src, size, low.data, view.output[0].len);
    if (view.first.shared) {
        src = view.first.suffix;
        size = view.first.after;
    } else {
        view.first.prefix = NULL;
        view.first.before = 0;
    }
    view.second = ff_vive_overlap_view(src, size, view.output[1].data, view.output[1].len);
    return view;
}
#endif
