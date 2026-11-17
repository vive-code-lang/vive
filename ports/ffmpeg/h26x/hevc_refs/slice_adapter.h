/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg HEVC reference picture list ABI. Copyright (C) 2012–2013
 * Guillaume Martres and Gildas Cocherel.
 */
#include <stdbool.h>
#include <stdint.h>

bool vive_hevc_slice_rpl(uint64_t);

int ff_hevc_slice_rpl(HEVCContext *s)
{
    return vive_hevc_slice_rpl((uintptr_t)s) ? 0 : AVERROR_INVALIDDATA;
}

static inline HEVCContext *hrpl_ctx(uint64_t ctx)
{
    return (HEVCContext *)(uintptr_t)ctx;
}

bool ff_vive_hrpl_layout(uint64_t ctx, uint64_t *slice, uint64_t *allocated,
                         uint64_t *first, uint64_t *end)
{
    HEVCContext *s = hrpl_ctx(ctx);
    *slice = s->slice_idx;
    *allocated = s->cur_frame->nb_rpl_elems;
    *first = s->pps->ctb_addr_rs_to_ts[s->sh.slice_segment_addr];
    *end = s->cur_frame->ctb_count;
    return true;
}

bool ff_vive_hrpl_ctb(uint64_t ctx, uint64_t at, uint64_t slice)
{
    HEVCFrame *f = hrpl_ctx(ctx)->cur_frame;
    f->rpl_tab[at] = &f->rpl[slice];
    return true;
}

bool ff_vive_hrpl_bind(uint64_t ctx, uint64_t first)
{
    HEVCFrame *f = hrpl_ctx(ctx)->cur_frame;
    f->refPicList = f->rpl_tab[first]->refPicList;
    return true;
}

bool ff_vive_hrpl_sizes(uint64_t ctx, uint64_t *before, uint64_t *after, uint64_t *long_term,
                        uint64_t *inter0, uint64_t *inter1)
{
    const RefPicList *rps = hrpl_ctx(ctx)->rps;
    *before = rps[ST_CURR_BEF].nb_refs;
    *after = rps[ST_CURR_AFT].nb_refs;
    *long_term = rps[LT_CURR].nb_refs;
    *inter0 = rps[INTER_LAYER0].nb_refs;
    *inter1 = rps[INTER_LAYER1].nb_refs;
    return true;
}

bool ff_vive_hrpl_selection(uint64_t ctx, uint64_t *type, uint64_t *current, uint64_t *maximum,
                            uint64_t *collocated, uint64_t *index)
{
    const HEVCContext *s = hrpl_ctx(ctx);
    *type = s->sh.slice_type;
    *current = !!s->pps->pps_curr_pic_ref_enabled_flag;
    *maximum = HEVC_MAX_REFS;
    *collocated = s->sh.collocated_list;
    *index = s->sh.collocated_ref_idx;
    return true;
}

bool ff_vive_hrpl_spec(uint64_t ctx, uint64_t list, uint64_t *wanted,
                       uint64_t *modified, uint64_t *size)
{
    const HEVCContext *s = hrpl_ctx(ctx);
    *wanted = s->sh.nb_refs[list];
    *modified = s->sh.rpl_modification_flag[list];
    *size = s->cur_frame->refPicList[list].nb_refs;
    return true;
}

bool ff_vive_hrpl_modification(uint64_t ctx, uint64_t list, uint64_t at, uint64_t *source)
{
    *source = hrpl_ctx(ctx)->sh.list_entry_lx[list][at];
    return true;
}

bool ff_vive_hrpl_clear(uint64_t ctx, uint64_t list)
{
    RefPicList *rpl = &hrpl_ctx(ctx)->cur_frame->refPicList[list];
    memset(rpl, 0, sizeof(*rpl));
    return true;
}

bool ff_vive_hrpl_current(uint64_t ctx, uint64_t list, uint64_t at)
{
    HEVCFrame *f = hrpl_ctx(ctx)->cur_frame;
    f->refPicList[list].ref[at] = f;
    f->refPicList[list].list[at] = f->poc;
    return true;
}

bool ff_vive_hrpl_copy(uint64_t ctx, uint64_t list, uint64_t at, uint64_t group,
                       uint64_t index, uint64_t long_ref)
{
    static const enum RPSType groups[] = {
        ST_CURR_BEF, ST_CURR_AFT, LT_CURR, INTER_LAYER0, INTER_LAYER1
    };
    HEVCContext *s = hrpl_ctx(ctx);
    RefPicList *dst = &s->cur_frame->refPicList[list];
    if (group == FF_ARRAY_ELEMS(groups)) {
        ff_vive_hrpl_current(ctx, list, at);
    } else {
        const RefPicList *src = &s->rps[groups[group]];
        dst->ref[at] = src->ref[index];
        dst->list[at] = src->list[index];
    }
    dst->isLongTerm[at] = long_ref;
    return true;
}

bool ff_vive_hrpl_length(uint64_t ctx, uint64_t list, uint64_t size)
{
    hrpl_ctx(ctx)->cur_frame->refPicList[list].nb_refs = size;
    return true;
}

bool ff_vive_hrpl_collocate(uint64_t ctx, uint64_t list, uint64_t at)
{
    HEVCContext *s = hrpl_ctx(ctx);
    s->collocated_ref = s->cur_frame->refPicList[list].ref[at];
    return true;
}

bool ff_vive_hrpl_empty(uint64_t ctx)
{
    av_log(hrpl_ctx(ctx)->avctx, AV_LOG_ERROR, "Zero refs in the frame RPS.\n");
    return true;
}

bool ff_vive_hrpl_invalid(uint64_t ctx)
{
    av_log(hrpl_ctx(ctx)->avctx, AV_LOG_ERROR, "Invalid reference index.\n");
    return true;
}
