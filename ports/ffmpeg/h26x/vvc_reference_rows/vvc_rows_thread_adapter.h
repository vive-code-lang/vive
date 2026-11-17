/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_vvc_reference_rows.h>

typedef struct VCRWJob {
    VVCContext *s;
    VVCTask *task;
    const SliceContext *sc;
    const CTU *ctu;
} VCRWJob;

bool ff_vcrw_requirement(uint64_t h, uint64_t side, uint64_t i, uint64_t *frame, uint64_t *row)
{
    const VCRWJob *j = (const void *)(uintptr_t)h;
    *frame = (uintptr_t)j->sc->rpl[side].refs[i].ref;
    *row = (int64_t)j->ctu->max_y[side][i];
    return true;
}

#if defined(CONFIG_LIBVIVE_VVC_THREADS) && CONFIG_LIBVIVE_VVC_THREADS
static void vt_reference_wait(VVCContext *, VVCTask *, VVCFrame *, unsigned, unsigned, int);
#endif
bool ff_vcrw_add_listener(uint64_t h, uint64_t side, uint64_t i, uint64_t frame, uint64_t row)
{
    VCRWJob *j = (void *)(uintptr_t)h;
    VVCFrame *ref = (void *)(uintptr_t)frame;
#if defined(CONFIG_LIBVIVE_VVC_THREADS) && CONFIG_LIBVIVE_VVC_THREADS
    vt_reference_wait(j->s, j->task, ref, side, i, row);
#else
    add_progress_listener(ref, &j->task->listener[side][i], j->task, j->s, VVC_PROGRESS_PIXEL, row);
#endif
    return true;
}
