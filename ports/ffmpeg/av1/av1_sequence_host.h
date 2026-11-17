/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "av1_context_api.h"

typedef struct {
    AVCodecContext *codec;
    const AV1RawSequenceHeader *seq;
} ViveAV1Sequence;

bool ff_vive_av1c_color(uint64_t job)
{
    ViveAV1Sequence *j = (ViveAV1Sequence *)(uintptr_t)job;
    AVCodecContext *c = j->codec;
    const AV1RawColorConfig *color = &j->seq->color_config;
    c->color_range = color->color_range ? AVCOL_RANGE_JPEG : AVCOL_RANGE_MPEG;
    c->color_primaries = color->color_primaries;
    c->colorspace = color->matrix_coefficients;
    c->color_trc = color->transfer_characteristics;
    return true;
}

bool ff_vive_av1c_chroma(uint64_t job, uint64_t location)
{
    ViveAV1Sequence *j = (ViveAV1Sequence *)(uintptr_t)job;
    AVCodecContext *c = j->codec;
    c->chroma_sample_location = location == AV1_CSP_VERTICAL ? AVCHROMA_LOC_LEFT : AVCHROMA_LOC_TOPLEFT;
    return true;
}

bool ff_vive_av1c_grain(uint64_t job, uint64_t flag)
{
    ViveAV1Sequence *j = (ViveAV1Sequence *)(uintptr_t)job;
    AVCodecContext *c = j->codec;
#if FF_API_CODEC_PROPS
FF_DISABLE_DEPRECATION_WARNINGS
    if (flag) c->properties |= FF_CODEC_PROPERTY_FILM_GRAIN;
    else c->properties &= ~FF_CODEC_PROPERTY_FILM_GRAIN;
FF_ENABLE_DEPRECATION_WARNINGS
#endif
    return true;
}

bool ff_vive_av1c_dimension(uint64_t codec, uint64_t width, uint64_t height, uint64_t *status)
{
    AVCodecContext *c = (AVCodecContext *)(uintptr_t)codec;
    *status = ff_set_dimensions(c, width, height);
    return true;
}

bool ff_vive_av1c_clock(uint64_t job, uint64_t *ticks, uint64_t *units, uint64_t *scale)
{
    ViveAV1Sequence *j = (ViveAV1Sequence *)(uintptr_t)job;
    *ticks = 1ULL + j->seq->timing_info.num_ticks_per_picture_minus_1;
    *units = j->seq->timing_info.num_units_in_display_tick;
    *scale = j->seq->timing_info.time_scale;
    return true;
}

bool ff_vive_av1c_rate(uint64_t job, uint64_t num, uint64_t den)
{
    ViveAV1Sequence *j = (ViveAV1Sequence *)(uintptr_t)job;
    AVCodecContext *c = j->codec;
    c->framerate = (AVRational){num, den};
    return true;
}

bool ff_vive_av1c_pixel(uint64_t job)
{
    ViveAV1Sequence *j = (ViveAV1Sequence *)(uintptr_t)job;
    AVCodecContext *c = j->codec;
    c->pix_fmt = get_sw_pixel_format(c, j->seq);
    return true;
}

static int set_context_with_sequence(AVCodecContext *c, const AV1RawSequenceHeader *seq)
{
    ViveAV1Sequence j = {c, seq};
    uint64_t status;
    c->profile = seq->seq_profile;
    c->level = seq->seq_level_idx[0];
    return vive_av1_sequence_context((uintptr_t)&j, (uintptr_t)c, seq->max_frame_width_minus_1,
                                     seq->max_frame_height_minus_1, c->width, c->height,
                                     seq->color_config.color_description_present_flag, seq->color_config.chroma_sample_position,
                                     seq->film_grain_params_present, seq->timing_info_present_flag, c->pix_fmt == AV_PIX_FMT_NONE,
                                     &status) ? (int)status : AVERROR_INVALIDDATA;
}
