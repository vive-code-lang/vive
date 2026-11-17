/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavcodec/vvc/refs.c"
#include "probe.h"

typedef struct ReadOnProgress {
    VVCProgressListener listener;
    const ProbeBlock *block;
    int completed_rows, woke_at, pixel;
} ReadOnProgress;

static void read_prediction(VVCProgressListener *listener)
{
    ReadOnProgress *read = (ReadOnProgress *)listener;
    read->woke_at = read->completed_rows;
    read->pixel = probe_copied_pixel(read->block, read->completed_rows);
}

void probe_wakeup(VVCFrame *ref, int required_row, const ProbeBlock *block)
{
    ReadOnProgress read = {
        .listener = { .vp = VVC_PROGRESS_PIXEL, .y = required_row, .progress_done = read_prediction },
        .block = block,
    };
    ref->progress = alloc_progress();
    av_assert0(ref->progress);
    ff_vvc_add_progress_listener(ref, &read.listener);
    for (int rows = 64; rows <= 192; rows += 64) {
        read.completed_rows = rows;
        ff_vvc_report_progress(ref, VVC_PROGRESS_PIXEL, rows);
    }
    printf(" woke=%d pixel=%d", read.woke_at, read.pixel);
    av_refstruct_unref(&ref->progress);
}
