/* SPDX-License-Identifier: LGPL-2.1-or-later
 * HEVC picture manager, copyright 2012–2013 Guillaume Martres and Gildas Cocherel.
 */
#include <dpb_adapter.h>

void ff_hevc_unref_frame(HEVCFrame *frame, int flags)
{
    uint64_t remaining;
    vive_hevc_ref_flags(frame->flags, (uint32_t)flags, &remaining);
    frame->flags = remaining;
    if (remaining)
        return;
    ff_progress_frame_unref(&frame->tf);
    av_frame_unref(frame->frame_grain);
    frame->needs_fg = 0;
    av_refstruct_unref(&frame->pps);
    av_refstruct_unref(&frame->tab_mvf);
    av_refstruct_unref(&frame->rpl);
    frame->nb_rpl_elems = 0;
    av_refstruct_unref(&frame->rpl_tab);
    frame->refPicList = NULL;
    av_refstruct_unref(&frame->hwaccel_picture_private);
}

const RefPicList *ff_hevc_get_ref_list(const HEVCFrame *ref, int x0, int y0)
{
    const HEVCSPS *sps = ref->pps->sps;
    uint64_t raster;
    vive_hevc_ref_ctb(x0, y0, sps->log2_ctb_size, sps->ctb_width, &raster);
    return ref->rpl_tab[ref->pps->ctb_addr_rs_to_ts[raster]]->refPicList;
}

void ff_hevc_clear_refs(HEVCLayerContext *l)
{
    vive_hevc_ref_clear((uintptr_t)l, FF_ARRAY_ELEMS(l->DPB), 0,
                        HEVC_FRAME_FLAG_SHORT_REF | HEVC_FRAME_FLAG_LONG_REF);
}

void ff_hevc_flush_dpb(HEVCContext *s)
{
    vive_hevc_ref_flush((uintptr_t)s, FF_ARRAY_ELEMS(s->layers), FF_ARRAY_ELEMS(s->layers[0].DPB));
}

static void unref_missing_refs(HEVCLayerContext *l)
{
    vive_hevc_ref_clear((uintptr_t)l, FF_ARRAY_ELEMS(l->DPB), HEVC_FRAME_FLAG_UNAVAILABLE, ~0U);
}

int ff_hevc_output_frames(HEVCContext *s, unsigned decode, unsigned display,
                          unsigned reorder, unsigned buffering, int discard)
{
    return hevc_refs_output(s, decode, display, reorder, buffering, discard);
}

static HEVCFrame *find_ref_idx(HEVCContext *s, HEVCLayerContext *l, int poc, uint8_t use_msb)
{
    uint64_t index, report;
    vive_hevc_ref_locate((uintptr_t)l, FF_ARRAY_ELEMS(l->DPB), (uint32_t)poc,
                         l->sps->log2_max_poc_lsb, use_msb, (uint32_t)s->poc, s->nal_unit_type,
                         &index, &report);
    if (report)
        av_log(s->avctx, AV_LOG_ERROR, "Could not find ref with POC %d\n", poc);
    return index < FF_ARRAY_ELEMS(l->DPB) ? &l->DPB[index] : NULL;
}

static void mark_ref(HEVCFrame *frame, int flag)
{
    uint64_t marked;
    vive_hevc_ref_mark(frame->flags, flag, &marked);
    frame->flags = marked;
}

#include <planes_adapter.h>
#include <alloc_adapter.h>
#include <slice_adapter.h>
#include <rps_adapter.h>
