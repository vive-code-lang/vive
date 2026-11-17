/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "frame_abi.h"

bool ff_vive_csei_frame_codec(uint64_t job, uint64_t *h264, uint64_t *vvc)
{
    const FFViveSEIOutput *o = csei_output(job);
    *h264 = IS_H264(o->codec);
    *vvc = IS_VVC(o->codec);
    return true;
}

bool ff_vive_csei_frame_packing(uint64_t job, uint64_t *present, uint64_t *kind,
                                uint64_t *interpretation, uint64_t *quincunx, uint64_t *first)
{
    const H2645SEIFramePacking *fp = &csei_output(job)->sei->frame_packing;
    *present = fp->present;
    *kind = fp->arrangement_type;
    *interpretation = fp->content_interpretation_type;
    *quincunx = fp->quincunx_sampling_flag;
    *first = fp->current_frame_is_frame0_flag;
    return true;
}

bool ff_vive_csei_frame_stereo(uint64_t job, uint64_t type, uint64_t invert,
                              uint64_t view, uint64_t *status)
{
    AVStereo3D *s = av_stereo3d_create_side_data(csei_output(job)->frame);
    *status = s ? 0 : (int64_t)AVERROR(ENOMEM);
    if (s) {
        s->type = type;
        s->flags = invert * AV_STEREO3D_FLAG_INVERT;
        s->view = view;
    }
    return true;
}

bool ff_vive_csei_frame_orientation(uint64_t job, uint64_t *present, uint64_t *rotation,
                                    uint64_t *horizontal, uint64_t *vertical)
{
    const H2645SEIDisplayOrientation *s = &csei_output(job)->sei->display_orientation;
    *present = s->present;
    *rotation = s->anticlockwise_rotation;
    *horizontal = s->hflip;
    *vertical = s->vflip;
    return true;
}

bool ff_vive_csei_frame_matrix(uint64_t job, uint64_t angle, uint64_t horizontal,
                               uint64_t vertical, uint64_t *status)
{
    AVFrameSideData *sd = av_frame_new_side_data(csei_output(job)->frame,
                                                 AV_FRAME_DATA_DISPLAYMATRIX, 9 * sizeof(int32_t));
    *status = sd ? 0 : (int64_t)AVERROR(ENOMEM);
    if (sd) {
        int32_t *matrix = (int32_t *)sd->data;
        av_display_rotation_set(matrix, (int64_t)angle / 65536.0);
        av_display_matrix_flip(matrix, horizontal, vertical);
    }
    return true;
}

bool ff_vive_csei_frame_has_caption(uint64_t job, uint64_t *present)
{
    *present = !!csei_output(job)->sei->a53_caption.buf_ref;
    return true;
}

bool ff_vive_csei_frame_add_caption(uint64_t job, uint64_t *added)
{
    FFViveSEIOutput *o = csei_output(job);
    *added = !!av_frame_new_side_data_from_buf(o->frame, AV_FRAME_DATA_A53_CC,
                                               o->sei->a53_caption.buf_ref);
    return true;
}

bool ff_vive_csei_frame_forget_caption(uint64_t job)
{
    csei_output(job)->sei->a53_caption.buf_ref = NULL;
    return true;
}

bool ff_vive_csei_frame_unref_caption(uint64_t job)
{
    av_buffer_unref(&csei_output(job)->sei->a53_caption.buf_ref);
    return true;
}

bool ff_vive_csei_frame_mark_caption(uint64_t job)
{
#if FF_API_CODEC_PROPS
FF_DISABLE_DEPRECATION_WARNINGS
    csei_output(job)->avctx->properties |= FF_CODEC_PROPERTY_CLOSED_CAPTIONS;
FF_ENABLE_DEPRECATION_WARNINGS
#endif
    return true;
}

bool ff_vive_csei_frame_afd(uint64_t job, uint64_t *present, uint64_t *value)
{
    const H2645SEIAFD *s = &csei_output(job)->sei->afd;
    *present = s->present;
    *value = s->active_format_description;
    return true;
}

bool ff_vive_csei_frame_add_afd(uint64_t job, uint64_t afd, uint64_t *added)
{
    AVFrameSideData *sd = av_frame_new_side_data(csei_output(job)->frame, AV_FRAME_DATA_AFD, 1);
    *added = !!sd;
    if (sd)
        *sd->data = afd;
    return true;
}

bool ff_vive_csei_frame_clear_afd(uint64_t job)
{
    csei_output(job)->sei->afd.present = 0;
    return true;
}

bool ff_vive_csei_frame_has_lcevc(uint64_t job, uint64_t *present)
{
    *present = !!csei_output(job)->sei->lcevc.info;
    return true;
}

bool ff_vive_csei_frame_lcevc(uint64_t job, uint64_t *status)
{
    FFViveSEIOutput *o = csei_output(job);
    *status = ff_frame_new_side_data_from_buf(o->avctx, o->frame,
                                             AV_FRAME_DATA_LCEVC, &o->sei->lcevc.info);
    return true;
}

bool ff_vive_csei_frame_model_present(uint64_t job, uint64_t *present)
{
    const H2645SEIFilmGrainCharacteristics *fgc = csei_output(job)->sei->film_grain_characteristics;
    *present = fgc && fgc->present;
    return true;
}

bool ff_vive_csei_frame_add_model(uint64_t job, uint64_t *model, uint64_t *status)
{
    AVFilmGrainParams *fgp = av_film_grain_params_create_side_data(csei_output(job)->frame);
    *model = (uintptr_t)fgp;
    *status = fgp ? 0 : (int64_t)AVERROR(ENOMEM);
    return true;
}

bool ff_vive_csei_frame_model_flags(uint64_t job, uint64_t *separate,
                                    uint64_t *repetitions, uint64_t *persistence)
{
    const H2645SEIFilmGrainCharacteristics *fgc = csei_output(job)->sei->film_grain_characteristics;
    *separate = fgc->separate_colour_description_present_flag;
    *repetitions = fgc->repetition_period;
    *persistence = fgc->persistence_flag;
    return true;
}

bool ff_vive_csei_frame_model_colour(uint64_t job, uint64_t *luma, uint64_t *chroma,
                                     uint64_t *full, uint64_t *primaries, uint64_t *trc, uint64_t *matrix)
{
    const H2645SEIFilmGrainCharacteristics *fgc = csei_output(job)->sei->film_grain_characteristics;
    *luma = fgc->bit_depth_luma;
    *chroma = fgc->bit_depth_chroma;
    *full = fgc->full_range;
    *primaries = fgc->color_primaries;
    *trc = fgc->transfer_characteristics;
    *matrix = fgc->matrix_coeffs;
    return true;
}

bool ff_vive_csei_frame_vui(uint64_t job, uint64_t *luma, uint64_t *chroma,
                            uint64_t *signal, uint64_t *full, uint64_t *description,
                            uint64_t *primaries, uint64_t *trc, uint64_t *matrix)
{
    const FFViveSEIOutput *o = csei_output(job);
    const H2645VUI *vui = o->vui;
    *luma = o->bit_depth_luma;
    *chroma = o->bit_depth_chroma;
    *signal = vui->video_signal_type_present_flag;
    *full = vui->video_full_range_flag;
    *description = vui->colour_description_present_flag;
    *primaries = vui->colour_primaries;
    *trc = vui->transfer_characteristics;
    *matrix = vui->matrix_coeffs;
    return true;
}

bool ff_vive_csei_frame_set_depth(uint64_t model, uint64_t luma, uint64_t chroma)
{
    AVFilmGrainParams *fgp = (void *)(uintptr_t)model;
    fgp->bit_depth_luma = luma;
    fgp->bit_depth_chroma = chroma;
    return true;
}

bool ff_vive_csei_frame_set_range(uint64_t model, uint64_t range)
{
    ((AVFilmGrainParams *)(uintptr_t)model)->color_range = range;
    return true;
}

bool ff_vive_csei_frame_set_colour(uint64_t model, uint64_t primaries, uint64_t trc, uint64_t matrix)
{
    AVFilmGrainParams *fgp = (void *)(uintptr_t)model;
    fgp->color_primaries = primaries;
    fgp->color_trc = trc;
    fgp->color_space = matrix;
    return true;
}

bool ff_vive_csei_frame_parameters(uint64_t job, uint64_t model, uint64_t subsampling_x,
                                   uint64_t subsampling_y)
{
    const FFViveSEIOutput *o = csei_output(job);
    const H2645SEIFilmGrainCharacteristics *fgc = o->sei->film_grain_characteristics;
    AVFilmGrainParams *fgp = (void *)(uintptr_t)model;
    AVFilmGrainH274Params *h = &fgp->codec.h274;
    fgp->type = AV_FILM_GRAIN_PARAMS_H274;
    fgp->width = o->frame->width;
    fgp->height = o->frame->height;
    fgp->seed = o->seed;
    fgp->subsampling_x = subsampling_x;
    fgp->subsampling_y = subsampling_y;
    h->model_id = fgc->model_id;
    h->blending_mode_id = fgc->blending_mode_id;
    h->log2_scale_factor = fgc->log2_scale_factor;
    memcpy(h->component_model_present, fgc->comp_model_present_flag, sizeof(h->component_model_present));
    memcpy(h->num_intensity_intervals, fgc->num_intensity_intervals, sizeof(h->num_intensity_intervals));
    memcpy(h->num_model_values, fgc->num_model_values, sizeof(h->num_model_values));
    memcpy(h->intensity_interval_lower_bound, fgc->intensity_interval_lower_bound, sizeof(h->intensity_interval_lower_bound));
    memcpy(h->intensity_interval_upper_bound, fgc->intensity_interval_upper_bound, sizeof(h->intensity_interval_upper_bound));
    memcpy(h->comp_model_value, fgc->comp_model_value, sizeof(h->comp_model_value));
    return true;
}

bool ff_vive_csei_frame_retain_model(uint64_t job, uint64_t present)
{
    FFViveSEIOutput *o = csei_output(job);
    o->sei->film_grain_characteristics->present = present;
#if FF_API_CODEC_PROPS
FF_DISABLE_DEPRECATION_WARNINGS
    o->avctx->properties |= FF_CODEC_PROPERTY_FILM_GRAIN;
FF_ENABLE_DEPRECATION_WARNINGS
#endif
    return true;
}

bool ff_vive_csei_frame_aom(uint64_t job, uint64_t *status)
{
#if CONFIG_HEVC_SEI
    FFViveSEIOutput *o = csei_output(job);
    *status = ff_aom_attach_film_grain_sets(&o->sei->aom_film_grain, o->frame);
#else
    *status = 0;
#endif
    return true;
}

int ff_h2645_sei_to_frame(AVFrame *frame, H2645SEI *sei, enum AVCodecID codec,
                          AVCodecContext *avctx, const H2645VUI *vui,
                          unsigned bit_depth_luma, unsigned bit_depth_chroma, int seed)
{
    FFViveSEIOutput o = { .sei = sei, .frame = frame, .avctx = avctx, .codec = codec,
                          .sd = &frame->side_data, .nb_sd = &frame->nb_side_data,
                          .vui = vui, .bit_depth_luma = bit_depth_luma,
                          .bit_depth_chroma = bit_depth_chroma, .seed = seed };
    uint64_t status;
    return vive_sei_frame((uintptr_t)&o, &status) ? (int)status : AVERROR_INVALIDDATA;
}
