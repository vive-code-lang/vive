/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg HEVC frame reference-picture ABI. Copyright (C) 2012–2013
 * Guillaume Martres and Gildas Cocherel.
 */
#include <stdbool.h>
#include <stdint.h>

bool vive_hevc_frame_rps(uint64_t, uint64_t, uint64_t *);
bool vive_hevc_frame_ref_count(const uint8_t *, size_t, uint64_t, uint64_t,
                               uint64_t, uint64_t, uint64_t *);

static inline HEVCContext *hrps_ctx(uint64_t ctx)
{
    return (HEVCContext *)(uintptr_t)ctx;
}

static inline HEVCLayerContext *hrps_layer(uint64_t layer)
{
    return (HEVCLayerContext *)(uintptr_t)layer;
}

static inline HEVCFrame *hrps_ref(uint64_t ref)
{
    return (HEVCFrame *)(uintptr_t)ref;
}

int ff_hevc_frame_rps(HEVCContext *s, HEVCLayerContext *l)
{
    uint64_t error;
    if (!vive_hevc_frame_rps((uintptr_t)s, (uintptr_t)l, &error) || error == 1)
        return AVERROR_INVALIDDATA;
    return error == 2 ? AVERROR(ENOMEM) : 0;
}

int ff_hevc_frame_nb_refs(const SliceHeader *sh, const HEVCPPS *pps, unsigned layer_idx)
{
    const ShortTermRPS *short_rps = sh->short_term_rps;
    const LongTermRPS *long_rps = &sh->long_term_rps;
    uint64_t count;
    if (sh->inter_layer_pred)
        av_assert0(pps->sps->vps->num_direct_ref_layers[layer_idx] < 2);
    vive_hevc_frame_ref_count(long_rps->used, long_rps->nb_refs,
                              short_rps ? short_rps->used : 0,
                              short_rps ? short_rps->num_delta_pocs : 0,
                              sh->inter_layer_pred, pps->pps_curr_pic_ref_enabled_flag, &count);
    return (int)count;
}

bool ff_vive_hrps_state(uint64_t ctx, uint64_t *current, uint64_t *type, uint64_t *recovery,
                        uint64_t *output_corrupt, uint64_t *show_all)
{
    const HEVCContext *s = hrps_ctx(ctx);
    *current = (uintptr_t)s->cur_frame;
    *type = s->nal_unit_type;
    *recovery = (uint32_t)s->recovery_poc;
    *output_corrupt = !!(s->avctx->flags & AV_CODEC_FLAG_OUTPUT_CORRUPT);
    *show_all = !!(s->avctx->flags2 & AV_CODEC_FLAG2_SHOW_ALL);
    return true;
}

bool ff_vive_hrps_shape(uint64_t ctx, uint64_t *poc, uint64_t *has_short, uint64_t *negative,
                        uint64_t *short_count, uint64_t *used, uint64_t *long_count, uint64_t *inter)
{
    const HEVCContext *s = hrps_ctx(ctx);
    const ShortTermRPS *st = s->sh.short_term_rps;
    *poc = (uint32_t)s->poc;
    *has_short = st != NULL;
    *negative = st ? st->num_negative_pics : 0;
    *short_count = st ? st->num_delta_pocs : 0;
    *used = st ? st->used : 0;
    *long_count = s->sh.long_term_rps.nb_refs;
    *inter = s->sh.inter_layer_pred;
    return true;
}

bool ff_vive_hrps_capacities(uint64_t layer, uint64_t *slots, uint64_t *lists, uint64_t *maximum)
{
    *slots = FF_ARRAY_ELEMS(hrps_layer(layer)->DPB);
    *lists = NB_RPS_TYPE;
    *maximum = HEVC_MAX_REFS;
    return true;
}

bool ff_vive_hrps_slot(uint64_t layer, uint64_t at, uint64_t *ref)
{
    *ref = (uintptr_t)&hrps_layer(layer)->DPB[at];
    return true;
}

bool ff_vive_hrps_clear_missing(uint64_t layer)
{
    unref_missing_refs(hrps_layer(layer));
    return true;
}

bool ff_vive_hrps_unref(uint64_t ref)
{
    ff_hevc_unref_frame(hrps_ref(ref), 0);
    return true;
}

bool ff_vive_hrps_mark(uint64_t ref, uint64_t mark)
{
    mark_ref(hrps_ref(ref), (int)mark);
    return true;
}

bool ff_vive_hrps_reset_list(uint64_t ctx, uint64_t group)
{
    hrps_ctx(ctx)->rps[group].nb_refs = 0;
    return true;
}

bool ff_vive_hrps_list_size(uint64_t ctx, uint64_t group, uint64_t *size)
{
    *size = hrps_ctx(ctx)->rps[group].nb_refs;
    return true;
}

bool ff_vive_hrps_delta(uint64_t ctx, uint64_t at, uint64_t *offset)
{
    *offset = (uint32_t)hrps_ctx(ctx)->sh.short_term_rps->delta_poc[at];
    return true;
}

bool ff_vive_hrps_long(uint64_t ctx, uint64_t at, uint64_t *poc, uint64_t *used, uint64_t *msb)
{
    const LongTermRPS *lt = &hrps_ctx(ctx)->sh.long_term_rps;
    *poc = (uint32_t)lt->poc[at];
    *used = lt->used[at];
    *msb = lt->poc_msb_present[at];
    return true;
}

bool ff_vive_hrps_base(uint64_t ctx, uint64_t layer, uint64_t *base, uint64_t *present,
                       uint64_t *poc)
{
    HEVCLayerContext *l0 = &hrps_ctx(ctx)->layers[0];
    av_assert0(hrps_layer(layer) != l0);
    *base = (uintptr_t)l0;
    *present = l0->cur_frame != NULL;
    *poc = l0->cur_frame ? (uint32_t)l0->cur_frame->poc : 0;
    return true;
}

bool ff_vive_hrps_lookup(uint64_t ctx, uint64_t layer, uint64_t poc, uint64_t msb,
                         uint64_t *ref, uint64_t *flags)
{
    HEVCFrame *f = find_ref_idx(hrps_ctx(ctx), hrps_layer(layer), (int32_t)poc, msb);
    *ref = (uintptr_t)f;
    *flags = f ? f->flags : 0;
    return true;
}

bool ff_vive_hrps_make_missing(uint64_t ctx, uint64_t layer, uint64_t poc, uint64_t *ref)
{
    *ref = (uintptr_t)generate_missing_ref(hrps_ctx(ctx), hrps_layer(layer), (int32_t)poc);
    return true;
}

bool ff_vive_hrps_corrupt(uint64_t ref)
{
    hrps_ref(ref)->flags |= HEVC_FRAME_FLAG_CORRUPT;
    return true;
}

bool ff_vive_hrps_append(uint64_t ctx, uint64_t group, uint64_t at, uint64_t ref)
{
    RefPicList *list = &hrps_ctx(ctx)->rps[group];
    list->list[at] = hrps_ref(ref)->poc;
    list->ref[at] = hrps_ref(ref);
    list->nb_refs++;
    return true;
}
