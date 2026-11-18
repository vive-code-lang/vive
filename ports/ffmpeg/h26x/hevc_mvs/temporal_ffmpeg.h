/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "temporal_api.h"

bool ff_vive_mvs_col_table(uint64_t job, uint64_t *present)
{
    const HEVCFrame *frame = hevc_motion(job)->s->collocated_ref;
    *present = frame && frame->tab_mvf;
    return true;
}

bool ff_vive_mvs_col_context(uint64_t job, uint64_t *poc, uint64_t *col_poc,
                             uint64_t *list, uint64_t *threaded,
                             uint64_t *count0, uint64_t *count1)
{
    const HEVCContext *s = hevc_motion(job)->s;
    *poc = (int64_t)s->poc;
    *col_poc = (int64_t)s->collocated_ref->poc;
    *list = s->sh.collocated_list;
    *threaded = s->avctx->active_thread_type == FF_THREAD_FRAME;
    *count0 = s->cur_frame->refPicList[0].nb_refs;
    *count1 = s->cur_frame->refPicList[1].nb_refs;
    return true;
}

bool ff_vive_mvs_col_await(uint64_t job, uint64_t row)
{
    ff_progress_frame_await(&hevc_motion(job)->s->collocated_ref->tf, row);
    return true;
}

static const MvField *hevc_col_field(const ViveHEVCMotion *m, uint64_t pu_x, uint64_t pu_y)
{
    return &m->s->collocated_ref->tab_mvf[pu_y * m->sps->min_pu_width + pu_x];
}

bool ff_vive_mvs_col_prediction(uint64_t job, uint64_t pu_x, uint64_t pu_y, uint64_t *flags)
{
    *flags = hevc_col_field(hevc_motion(job), pu_x, pu_y)->pred_flag;
    return true;
}

bool ff_vive_mvs_col_source(uint64_t job, uint64_t x, uint64_t y, uint64_t pu_x,
                            uint64_t pu_y, uint64_t list, uint64_t *vector,
                            uint64_t *ref_poc, uint64_t *longterm)
{
    const ViveHEVCMotion *m = hevc_motion(job);
    const MvField *field = hevc_col_field(m, pu_x, pu_y);
    const RefPicList *rpl = &ff_hevc_get_ref_list(m->s->collocated_ref, x, y)[list];
    int idx = field->ref_idx[list];
    *vector = hevc_pack_mv(field->mv[list]);
    *ref_poc = (int64_t)rpl->list[idx];
    *longterm = rpl->isLongTerm[idx];
    return true;
}
