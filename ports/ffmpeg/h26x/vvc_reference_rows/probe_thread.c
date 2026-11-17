/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavcodec/vvc/refs.h"
static void capture_listener(VVCFrame *ref, VVCProgressListener *listener);
#define ff_vvc_add_progress_listener capture_listener
#include "libavcodec/vvc/thread.c"
#undef ff_vvc_add_progress_listener

static void capture_listener(VVCFrame *ref, VVCProgressListener *listener)
{
    printf(" %d:%d", ref->poc, listener->y);
    av_assert0(listener->vp == VVC_PROGRESS_PIXEL && listener->progress_done);
}

void probe_schedule(VVCFrameContext *fc, const SliceContext *sc);
void probe_schedule(VVCFrameContext *fc, const SliceContext *sc)
{
    static VVCContext decoder;
    VVCFrameThread ft = { 0 };
    VVCTask task = { .fc = fc };
    fc->ft = &ft;
    schedule_inter(&decoder, fc, sc, &task, 0);
    printf(" listeners=%d credits=%d\n", atomic_load(&ft.nb_scheduled_listeners),
           atomic_load(&task.target_inter_score));
    fc->ft = NULL;
}
