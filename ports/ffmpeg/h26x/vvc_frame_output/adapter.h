/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_vvc_frame_output.h"

typedef struct VVCPictureJob {
    VVCContext *s;
    VVCFrameContext *fc;
    SliceContext *sc;
    const AVFilmGrainParams *grain;
} VVCPictureJob;
typedef uint64_t PWord;
static inline VVCPictureJob *vpic(PWord h) { return (VVCPictureJob *)(uintptr_t)h; }

bool ff_vive_vpic_tid0(PWord job)
{
    VVCPictureJob *j = vpic(job);
    j->s->poc_tid0 = j->fc->ps.ph.poc;
    return true;
}

bool ff_vive_vpic_unit_kind(PWord job, PWord i, PWord *kind)
{
    VVCPictureJob *j = vpic(job);
    *kind = j->s->current_frame.units[i].type;
    return true;
}

bool ff_vive_vpic_prefix(PWord job, PWord i, PWord *status)
{
    VVCPictureJob *j = vpic(job);
    *status = ff_vvc_sei_decode(&j->fc->sei, j->s->current_frame.units[i].content_ref, j->fc);
    return true;
}

bool ff_vive_vpic_new_ref(PWord job, PWord *result)
{
    VVCPictureJob *j = vpic(job);
    *result = ff_vvc_set_new_ref(j->s, j->fc, &j->fc->frame);
    return true;
}

bool ff_vive_vpic_side_data(PWord job, PWord *result)
{
    VVCPictureJob *j = vpic(job);
    *result = ff_h2645_sei_to_frame(j->fc->ref->frame, &j->fc->sei.common, AV_CODEC_ID_VVC, j->s->avctx,
                                   NULL, j->fc->ps.sps->bit_depth, j->fc->ps.sps->bit_depth, j->fc->ref->poc);
    return true;
}

bool ff_vive_vpic_grain_presence(PWord job, PWord *h274, PWord *aom, PWord *exporting, PWord *hardware)
{
    VVCPictureJob *j = vpic(job);
    H2645SEI *sei = &j->fc->sei.common;
    *h274 = sei->film_grain_characteristics && sei->film_grain_characteristics->present;
    *aom = sei->aom_film_grain.enable;
    *exporting = j->s->avctx->export_side_data & AV_CODEC_EXPORT_DATA_FILM_GRAIN;
    *hardware = j->s->avctx->hwaccel != NULL;
    return true;
}

bool ff_vive_vpic_flag_grain(PWord job, PWord needs)
{
    VVCPictureJob *j = vpic(job);
    j->fc->ref->needs_fg = needs;
    return true;
}

bool ff_vive_vpic_h274_supported(PWord job, PWord *result)
{
    VVCPictureJob *j = vpic(job);
    *result = ff_h274_film_grain_params_supported(j->fc->sei.common.film_grain_characteristics->model_id,
                                               j->fc->ref->frame->format);
    return true;
}

bool ff_vive_vpic_grain_available(PWord job, PWord *result)
{
    VVCPictureJob *j = vpic(job);
    *result = av_film_grain_params_select(j->fc->ref->frame) != NULL;
    return true;
}

bool ff_vive_vpic_warn(PWord job)
{
    VVCPictureJob *j = vpic(job);
    av_log_once(j->s->avctx, AV_LOG_WARNING, AV_LOG_DEBUG, &j->s->film_grain_warning_shown,
                "Unsupported film grain parameters. Ignoring film grain.\n");
    return true;
}

bool ff_vive_vpic_grain_geometry(PWord job)
{
    VVCPictureJob *j = vpic(job);
    VVCFrame *ref = j->fc->ref;
    ref->frame_grain->format = ref->frame->format;
    ref->frame_grain->width = ref->frame->width;
    ref->frame_grain->height = ref->frame->height;
    return true;
}

bool ff_vive_vpic_grain_storage(PWord job, PWord *result)
{
    VVCPictureJob *j = vpic(job);
    *result = ff_thread_get_buffer(j->s->avctx, j->fc->ref->frame_grain, 0);
    return true;
}

bool ff_vive_vpic_grain_props(PWord job, PWord *result)
{
    VVCPictureJob *j = vpic(job);
    *result = av_frame_copy_props(j->fc->ref->frame_grain, j->fc->ref->frame);
    return true;
}

bool ff_vive_vpic_bump(PWord job)
{
    VVCPictureJob *j = vpic(job);
    ff_vvc_bump_frame(j->s, j->fc);
    return true;
}

bool ff_vive_vpic_clear_output(PWord job)
{
    VVCPictureJob *j = vpic(job);
    av_frame_unref(j->fc->output_frame);
    return true;
}

bool ff_vive_vpic_output(PWord job, PWord *result)
{
    VVCPictureJob *j = vpic(job);
    *result = ff_vvc_output_frame(j->s, j->fc, j->fc->output_frame, j->sc->sh.r->sh_no_output_of_prior_pics_flag, 0);
    return true;
}

bool ff_vive_vpic_rpl(PWord job, PWord *result)
{
    VVCPictureJob *j = vpic(job);
    *result = ff_vvc_frame_rpl(j->s, j->fc, j->sc);
    return true;
}

bool ff_vive_vpic_thread(PWord job, PWord *result)
{
    VVCPictureJob *j = vpic(job);
    *result = ff_vvc_frame_thread_init(j->fc);
    return true;
}

bool ff_vive_vpic_has_ref(PWord job, PWord *result)
{
    VVCPictureJob *j = vpic(job);
    *result = j->fc->ref != NULL;
    return true;
}

bool ff_vive_vpic_unref(PWord job)
{
    VVCPictureJob *j = vpic(job);
    ff_vvc_unref_frame(j->fc, j->fc->ref, ~0);
    return true;
}

bool ff_vive_vpic_clear_ref(PWord job)
{
    VVCPictureJob *j = vpic(job);
    j->fc->ref = NULL;
    return true;
}

bool ff_vive_vpic_select_grain(PWord job, PWord *kind)
{
    VVCPictureJob *j = vpic(job);
    av_assert0(j->fc->ref->frame_grain->buf[0]);
    j->grain = av_film_grain_params_select(j->fc->ref->frame);
    *kind = j->grain->type;
    return true;
}

bool ff_vive_vpic_draw_h274(PWord job, PWord *result)
{
    VVCPictureJob *j = vpic(job);
    *result = ff_h274_apply_film_grain(j->fc->ref->frame_grain, j->fc->ref->frame, j->grain);
    return true;
}

bool ff_vive_vpic_draw_aom(PWord job, PWord *result)
{
    VVCPictureJob *j = vpic(job);
    *result = ff_aom_apply_film_grain(j->fc->ref->frame_grain, j->fc->ref->frame, j->grain);
    return true;
}

bool ff_vive_vpic_bad_grain(PWord job)
{
    av_assert0(0);
    return true;
}

bool ff_vive_vpic_digest_init(PWord job, PWord *result)
{
    VVCPictureJob *j = vpic(job);
    *result = ff_h274_hash_init(&j->s->hash_ctx, j->fc->sei.picture_hash.hash_type);
    return true;
}

bool ff_vive_vpic_verify(PWord job, PWord *result)
{
    VVCPictureJob *j = vpic(job);
    *result = ff_h274_hash_verify(j->s->hash_ctx, &j->fc->sei.picture_hash, j->fc->ref->frame,
                                  j->fc->ps.pps->width, j->fc->ps.pps->height);
    return true;
}

bool ff_vive_vpic_log_digest(PWord job, PWord code)
{
    VVCPictureJob *j = vpic(job);
    av_log(j->s->avctx, (int)code < 0 ? AV_LOG_ERROR : AV_LOG_DEBUG,
           "Verifying checksum for frame with decode_order %d: %s\n",
           (int)j->fc->decode_order, (int)code < 0 ? "incorrect" : "correct");
    return true;
}

static int frame_start(VVCContext *s, VVCFrameContext *fc, SliceContext *sc)
{
    VVCPictureJob job = { .s = s, .fc = fc, .sc = sc };
    PWord status;
    return vive_vvc_begin_picture((uintptr_t)&job, s->temporal_id, fc->ps.ph.r->ph_non_ref_pic_flag,
                                  IS_RASL(s) || IS_RADL(s), IS_IDR(s), s->current_frame.nb_units,
                                  VVC_PREFIX_SEI_NUT, &status) ? (int)status : AVERROR_INVALIDDATA;
}
static int frame_end(VVCContext *s, VVCFrameContext *fc)
{
    VVCPictureJob job = { .s = s, .fc = fc };
    PWord status;
    return vive_vvc_finish_picture((uintptr_t)&job, fc->ref->needs_fg, s->avctx->hwaccel != NULL,
                                   s->avctx->err_recognition & AV_EF_CRCCHECK, fc->sei.picture_hash.present,
                                   s->avctx->err_recognition & AV_EF_EXPLODE, AVERROR_BUG, &status) ?
           (int)status : AVERROR_INVALIDDATA;
}
