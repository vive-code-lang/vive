/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_vvc_dpb.h>

typedef struct VDPJob {
    VVCContext *s;
    VVCFrameContext *fc;
    AVFrame *out;
    AVFrame **new_frame;
    VVCFrame *admitted;
} VDPJob;

static VVCFrame *alloc_frame(VVCContext *, VVCFrameContext *);

bool ff_vdp_row(uint64_t h, uint64_t i, uint64_t *flags, uint64_t *poc, uint64_t *sequence, uint64_t *occupied)
{
    const VVCFrame *f = &((VDPJob *)(uintptr_t)h)->fc->DPB[i];
    *flags = f->flags;
    *poc = (uint32_t)f->poc;
    *sequence = f->sequence;
    *occupied = f->frame && f->frame->buf[0] ? (uintptr_t)f : 0;
    return true;
}

bool ff_vdp_unref(uint64_t h, uint64_t i, uint64_t flags)
{
    VDPJob *j = (void *)(uintptr_t)h;
    ff_vvc_unref_frame(j->fc, &j->fc->DPB[i], flags);
    return true;
}

bool ff_vdp_note(uint64_t h, uint64_t i, uint64_t flags)
{
    ((VDPJob *)(uintptr_t)h)->fc->DPB[i].flags |= flags;
    return true;
}

bool ff_vdp_seq_set(uint64_t h, uint64_t sequence)
{
    ((VDPJob *)(uintptr_t)h)->s->seq_output = sequence;
    return true;
}

bool ff_vdp_pictures(uint64_t h, uint64_t i, uint64_t *image, uint64_t *grain, uint64_t *uses_grain)
{
    const VVCFrame *f = &((VDPJob *)(uintptr_t)h)->fc->DPB[i];
    *image = (uintptr_t)f->frame;
    *grain = (uintptr_t)f->frame_grain;
    *uses_grain = f->needs_fg;
    return true;
}

bool ff_vdp_corrupt(uint64_t image)
{
    ((AVFrame *)(uintptr_t)image)->flags |= AV_FRAME_FLAG_CORRUPT;
    return true;
}

bool ff_vdp_retain(uint64_t h, uint64_t image, uint64_t *rc)
{
    *rc = (int64_t)av_frame_ref(((VDPJob *)(uintptr_t)h)->out, (const void *)(uintptr_t)image);
    return true;
}

bool ff_vdp_ungrain(uint64_t h)
{
    av_frame_remove_side_data(((VDPJob *)(uintptr_t)h)->out, AV_FRAME_DATA_FILM_GRAIN_PARAMS);
    return true;
}

bool ff_vdp_logged(uint64_t h, uint64_t poc)
{
    av_log(((VDPJob *)(uintptr_t)h)->s->avctx, AV_LOG_DEBUG, "Output frame with POC %d.\n", (int32_t)poc);
    return true;
}

bool ff_vdp_duplicate(uint64_t h, uint64_t poc)
{
    av_log(((VDPJob *)(uintptr_t)h)->s->avctx, AV_LOG_ERROR, "Duplicate POC in a sequence: %d.\n", (int32_t)poc);
    return true;
}

bool ff_vdp_alloc(uint64_t h, uint64_t *present, uint64_t *flags)
{
    VDPJob *j = (void *)(uintptr_t)h;
    j->admitted = alloc_frame(j->s, j->fc);
    *present = !!j->admitted;
    *flags = j->admitted ? j->admitted->flags : 0;
    return true;
}

bool ff_vdp_unit(uint64_t h, uint64_t i, uint64_t *nal, uint64_t *has_body)
{
    const CodedBitstreamUnit *u = &((VDPJob *)(uintptr_t)h)->s->current_frame.units[i];
    *nal = u->type;
    *has_body = !!u->content_ref;
    return true;
}

bool ff_vdp_slice(uint64_t h, uint64_t i, uint64_t *kind)
{
    const CodedBitstreamUnit *u = &((VDPJob *)(uintptr_t)h)->s->current_frame.units[i];
    *kind = ((const H266RawSliceHeader *)u->content_ref)->sh_slice_type;
    return true;
}

bool ff_vdp_kind(uint64_t h, uint64_t kind, uint64_t key)
{
    static const enum AVPictureType types[] = { AV_PICTURE_TYPE_B, AV_PICTURE_TYPE_P, AV_PICTURE_TYPE_I };
    AVFrame *f = ((VDPJob *)(uintptr_t)h)->admitted->frame;
    f->pict_type = types[kind];
    if (key)
        f->flags |= AV_FRAME_FLAG_KEY;
    return true;
}

bool ff_vdp_crop(uint64_t h, uint64_t *hs, uint64_t *vs, uint64_t *l, uint64_t *r, uint64_t *t, uint64_t *b)
{
    const VVCFrameContext *fc = ((VDPJob *)(uintptr_t)h)->fc;
    const H266RawPPS *p = fc->ps.pps->r;
    *hs = fc->ps.sps->hshift[CHROMA];
    *vs = fc->ps.sps->vshift[CHROMA];
    *l = p->pps_conf_win_left_offset;
    *r = p->pps_conf_win_right_offset;
    *t = p->pps_conf_win_top_offset;
    *b = p->pps_conf_win_bottom_offset;
    return true;
}

bool ff_vdp_commit(uint64_t h, uint64_t flags, uint64_t poc, uint64_t sequence,
                   uint64_t left, uint64_t right, uint64_t top, uint64_t bottom)
{
    VDPJob *j = (void *)(uintptr_t)h;
    VVCFrame *f = j->admitted;
    *j->new_frame = f->frame;
    j->fc->ref = f;
    f->poc = (int32_t)poc;
    f->sequence = sequence;
    f->flags = flags;
    f->frame->crop_left = left;
    f->frame->crop_right = right;
    f->frame->crop_top = top;
    f->frame->crop_bottom = bottom;
    return true;
}

static int ff_vdp_admit(VVCContext *s, VVCFrameContext *fc, AVFrame **frame)
{
    VDPJob j = { .s = s, .fc = fc, .new_frame = frame };
    const H266RawPictureHeader *ph = fc->ps.ph.r;
    uint64_t rc;
    if (!vive_vdp_new((uintptr_t)&j, FF_ARRAY_ELEMS(fc->DPB), s->seq_decode, (uint32_t)fc->ps.ph.poc,
                      s->vcl_unit_type, ph->ph_inter_slice_allowed_flag, s->current_frame.nb_units,
                      s->no_output_before_recovery_flag, GDR_IS_RECOVERED(s),
                      ph->ph_pic_output_flag, ph->ph_non_ref_pic_flag, &rc))
        return AVERROR_BUG;
    return rc == 0 ? 0 : rc == 1 ? AVERROR_INVALIDDATA : AVERROR(ENOMEM);
}

static int ff_vdp_output(VVCContext *s, VVCFrameContext *fc, AVFrame *out, int discard, int flush)
{
    VDPJob j = { .s = s, .fc = fc, .out = out };
    const VVCSPS *sps = fc->ps.sps;
    int reorder = sps ? sps->r->sps_dpb_params.dpb_max_num_reorder_pics[sps->r->sps_max_sublayers_minus1] : 0;
    uint64_t rc;
    return vive_vdp_output((uintptr_t)&j, FF_ARRAY_ELEMS(fc->DPB), s->seq_output, s->seq_decode,
                           (uint32_t)fc->ps.ph.poc, discard, flush, !!sps, reorder,
                           !!(s->avctx->export_side_data & AV_CODEC_EXPORT_DATA_FILM_GRAIN), &rc) ? (int)rc : AVERROR_BUG;
}

static void ff_vdp_bump(VVCContext *s, VVCFrameContext *fc)
{
    VDPJob j = { .s = s, .fc = fc };
    const VVCSPS *sps = fc->ps.sps;
    int limit = sps ? sps->r->sps_dpb_params.dpb_max_dec_pic_buffering_minus1[sps->r->sps_max_sublayers_minus1] + 1 : 0;
    vive_vdp_bump((uintptr_t)&j, FF_ARRAY_ELEMS(fc->DPB), s->seq_output, (uint32_t)fc->ps.ph.poc, limit);
}

static VVCFrame *ff_vdp_find(VVCContext *s, VVCFrameContext *fc, int poc, int msb)
{
    VDPJob j = { .s = s, .fc = fc };
    uint64_t index;
    vive_vdp_find((uintptr_t)&j, FF_ARRAY_ELEMS(fc->DPB), s->seq_decode, (uint32_t)poc,
                  fc->ps.sps->max_pic_order_cnt_lsb, msb, (uintptr_t)fc->ref, &index);
    return index == FF_ARRAY_ELEMS(fc->DPB) ? NULL : &fc->DPB[index];
}
