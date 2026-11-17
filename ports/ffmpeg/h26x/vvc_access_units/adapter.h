/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_vvc_access_units.h"

typedef uint64_t AWord;
typedef struct VVCAccessUnit {
    VVCContext *s;
    VVCFrameContext *fc;
    AVPacket *packet;
    const CodedBitstreamH266Context *cbs;
    H2645NAL *nal;
    CodedBitstreamUnit *unit;
    SliceContext *sc;
} VVCAccessUnit;
static inline VVCAccessUnit *vau(AWord j) { return (VVCAccessUnit *)(uintptr_t)j; }

#define VAU_RESULT(name, ...) bool ff_vive_vau_##name(AWord job, AWord *result) { \
    VVCAccessUnit *a = vau(job); *result = (__VA_ARGS__); return true; }
#define VAU_ACTION(name, ...) bool ff_vive_vau_##name(AWord job) { \
    VVCAccessUnit *a = vau(job); __VA_ARGS__; return true; }

VAU_RESULT(read, ff_cbs_read_packet(a->s->cbc, &a->s->current_frame, a->packet))
VAU_ACTION(bad_packet, av_log(a->s->avctx, AV_LOG_ERROR, "Failed to read packet.\n"))
VAU_RESULT(count, a->s->current_frame.nb_units)
VAU_ACTION(eos, a->s->last_eos = 1)
VAU_ACTION(multilayer, avpriv_report_missing_feature(a->fc->log_ctx, "Decoding of multilayer bitstreams"))
VAU_RESULT(aps, ff_vvc_decode_aps(&a->s->ps, a->unit))
VAU_ACTION(suffix, ff_vvc_sei_decode(&a->fc->sei, a->unit->content_ref, a->fc))
VAU_RESULT(has_ref, a->fc->ref != NULL)
VAU_ACTION(report, ff_vvc_report_frame_finished(a->fc->ref))
VAU_RESULT(slices, a->fc->nb_slices)
VAU_RESULT(reserve, slices_realloc(a->fc))
VAU_RESULT(frame_ps, ff_vvc_decode_frame_ps(a->fc, a->s))
VAU_RESULT(setup, frame_context_setup(a->fc, a->s))
VAU_RESULT(header, ff_vvc_decode_sh(&a->sc->sh, &a->fc->ps, a->unit))
VAU_RESULT(first_picture, frame_start(a->s, a->fc, a->sc))
VAU_RESULT(intra, IS_I(a->sc->sh.r))
VAU_RESULT(rpl, ff_vvc_slice_rpl(a->s, a->fc, a->sc))
VAU_ACTION(bad_rpl, av_log(a->fc->log_ctx, AV_LOG_WARNING,
           "Error constructing the reference lists for the current slice.\n"))
VAU_ACTION(missing_first, av_log(a->fc->log_ctx, AV_LOG_ERROR, "First slice in a frame missing.\n"))
VAU_ACTION(symmetric, smvd_ref_idx(a->fc, a->sc))
VAU_RESULT(entries, slice_init_entry_points(a->sc, a->fc, a->nal, a->unit))
VAU_RESULT(hardware, a->s->avctx->hwaccel != NULL)
VAU_RESULT(hw_start, FF_HW_CALL(a->s->avctx, start_frame, a->packet->buf, NULL, 0))
VAU_RESULT(hw_slice, FF_HW_CALL(a->s->avctx, decode_slice, a->nal->raw_data, a->nal->raw_size))
#undef VAU_RESULT
#undef VAU_ACTION

bool ff_vive_vau_reset(AWord job)
{
    VVCAccessUnit *a = vau(job);
    a->s->last_eos = a->s->eos;
    a->s->eos = 0;
    a->fc->ref = NULL;
    ff_cbs_fragment_reset(&a->s->current_frame);
    return true;
}
bool ff_vive_vau_select(AWord job, AWord i, AWord *kind, AWord *temporal, AWord *layer)
{
    VVCAccessUnit *a = vau(job);
    a->unit = &a->s->current_frame.units[i];
    a->nal = &a->cbs->common.read_packet.nals[i];
    *kind = a->unit->type;
    *temporal = a->nal->temporal_id;
    *layer = a->nal->nuh_layer_id;
    return true;
}
bool ff_vive_vau_temporal(AWord job, AWord temporal)
{
    vau(job)->s->temporal_id = temporal;
    return true;
}
bool ff_vive_vau_bad_unit(AWord job, AWord index)
{
    av_log(vau(job)->s->avctx, AV_LOG_WARNING, "Error parsing NAL unit #%d.\n", (int)index);
    return true;
}
bool ff_vive_vau_slice(AWord job, AWord index)
{
    VVCAccessUnit *a = vau(job);
    a->sc = a->fc->slices[index];
    av_refstruct_replace(&a->sc->ref, a->unit->content_ref);
    a->s->vcl_unit_type = a->nal->type;
    return true;
}
bool ff_vive_vau_dimensions(AWord job, AWord *fmt, AWord *w, AWord *h, AWord *old, AWord *ow, AWord *oh)
{
    VVCAccessUnit *a = vau(job);
    *fmt = a->fc->ps.sps->pix_fmt;
    *w = a->fc->ps.pps->width;
    *h = a->fc->ps.pps->height;
    *old = a->s->avctx->sw_pix_fmt;
    *ow = a->s->avctx->coded_width;
    *oh = a->s->avctx->coded_height;
    return true;
}
bool ff_vive_vau_coded(AWord job, AWord fmt, AWord w, AWord h)
{
    AVCodecContext *c = vau(job)->s->avctx;
    c->sw_pix_fmt = fmt;
    c->coded_width = w;
    c->coded_height = h;
    return true;
}
bool ff_vive_vau_formats(AWord job, AWord *hw, AWord *p8, AWord *p10)
{
    *hw = CONFIG_VVC_VAAPI_HWACCEL;
    *p8 = AV_PIX_FMT_YUV420P;
    *p10 = AV_PIX_FMT_YUV420P10;
    return true;
}
bool ff_vive_vau_format(AWord job, AWord offer, AWord *selected)
{
    AVCodecContext *c = vau(job)->s->avctx;
    enum AVPixelFormat choices[] = { AV_PIX_FMT_VAAPI, c->sw_pix_fmt, AV_PIX_FMT_NONE };
    c->pix_fmt = ff_get_format(c, choices + !offer);
    *selected = (int)c->pix_fmt;
    return true;
}
bool ff_vive_vau_crop(AWord job, AWord *left, AWord *right, AWord *top, AWord *bottom, AWord *sx, AWord *sy)
{
    const VVCFrameContext *f = vau(job)->fc;
    const H266RawPPS *p = f->ps.pps->r;
    *left = p->pps_conf_win_left_offset;
    *right = p->pps_conf_win_right_offset;
    *top = p->pps_conf_win_top_offset;
    *bottom = p->pps_conf_win_bottom_offset;
    *sx = f->ps.sps->hshift[CHROMA];
    *sy = f->ps.sps->vshift[CHROMA];
    return true;
}
bool ff_vive_vau_display(AWord job, AWord w, AWord h)
{
    AVCodecContext *c = vau(job)->s->avctx;
    c->width = w;
    c->height = h;
    return true;
}
bool ff_vive_vau_commit(AWord job, AWord count)
{
    vau(job)->fc->nb_slices = count;
    return true;
}

static int decode_nal_units(VVCContext *s, VVCFrameContext *fc, AVPacket *packet)
{
    VVCAccessUnit a = { .s = s, .fc = fc, .packet = packet, .cbs = s->cbc->priv_data };
    AWord status;
    return vive_vvc_access_unit((uintptr_t)&a, AVERROR_INVALIDDATA, AVERROR_PATCHWELCOME, &status) ?
           (int)status : AVERROR_INVALIDDATA;
}
