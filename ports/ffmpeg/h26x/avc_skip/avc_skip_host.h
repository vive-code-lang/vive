/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Calls from the skipped-macroblock procedure into the selected AVC decoder services.
 */
#include "libavcodec/h264dec.h"
#include "avc_skip_adapter.h"

static inline FFViveSkipContext *skip_context(uint64_t handle)
{
    return (FFViveSkipContext *)(uintptr_t)handle;
}

bool ff_vive_avcs_neighbours(uint64_t handle, uint64_t kind)
{
    FFViveSkipContext *j = skip_context(handle);
    j->ops->neighbours(j->h, j->sl, (int)kind);
    return true;
}

bool ff_vive_avcs_caches(uint64_t handle, uint64_t kind)
{
    FFViveSkipContext *j = skip_context(handle);
    j->ops->caches(j->h, j->sl, (int)kind);
    return true;
}

bool ff_vive_avcs_direct(uint64_t handle, uint64_t kind, uint64_t *result)
{
    FFViveSkipContext *j = skip_context(handle);
    int type = kind;
    ff_h264_pred_direct_motion(j->h, j->sl, &type);
    *result = (uint32_t)type;
    return true;
}

bool ff_vive_avcs_predict(uint64_t handle)
{
    FFViveSkipContext *j = skip_context(handle);
    j->ops->predict(j->h, j->sl);
    return true;
}

bool ff_vive_avcs_writeback(uint64_t handle, uint64_t kind)
{
    FFViveSkipContext *j = skip_context(handle);
    j->ops->writeback(j->h, j->sl, kind);
    return true;
}

void ff_vive_avcs_publish(const FFViveSkipContext *job, uint32_t kind)
{
    const H264Context *h = job->h;
    H264SliceContext *sl = job->sl;
    int xy = sl->mb_xy;
    h->cur_pic.mb_type[xy] = kind;
    h->cur_pic.qscale_table[xy] = sl->qscale;
    h->slice_table[xy] = sl->slice_num;
    sl->prev_mb_skipped = 1;
}
