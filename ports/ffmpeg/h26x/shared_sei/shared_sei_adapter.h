/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_shared_sei.h"

typedef struct FFViveSEIMessage {
    H2645SEI *sei;
    enum AVCodecID codec;
    GetBitContext *bits;
    GetByteContext *bytes;
    void *logctx;
} FFViveSEIMessage;

static FFViveSEIMessage *csei_message(uint64_t job)
{
    return (FFViveSEIMessage *)(uintptr_t)job;
}

#include "userdata_adapter.h"

bool ff_vive_csei_bits(uint64_t job, uint64_t width, uint64_t *value)
{
    *value = get_bits_long(csei_message(job)->bits, width);
    return true;
}

bool ff_vive_csei_skip(uint64_t job, uint64_t width)
{
    skip_bits(csei_message(job)->bits, width);
    return true;
}

bool ff_vive_csei_ue(uint64_t job, uint64_t *value)
{
    *value = get_ue_golomb_long(csei_message(job)->bits);
    return true;
}

bool ff_vive_csei_se(uint64_t job, uint64_t *value)
{
    *value = (int64_t)get_se_golomb_long(csei_message(job)->bits);
    return true;
}

bool ff_vive_csei_advance(uint64_t job, uint64_t count)
{
    bytestream2_skipu(csei_message(job)->bytes, count);
    return true;
}

bool ff_vive_csei_orientation(uint64_t job, uint64_t present)
{
    csei_message(job)->sei->display_orientation.present = present;
    return true;
}

bool ff_vive_csei_flip(uint64_t job, uint64_t horizontal, uint64_t vertical, uint64_t angle)
{
    H2645SEIDisplayOrientation *d = &csei_message(job)->sei->display_orientation;
    d->hflip = horizontal;
    d->vflip = vertical;
    d->anticlockwise_rotation = angle;
    return true;
}

bool ff_vive_csei_pack_begin(uint64_t job, uint64_t id, uint64_t cancel, uint64_t present)
{
    H2645SEIFramePacking *f = &csei_message(job)->sei->frame_packing;
    f->arrangement_id = id;
    f->arrangement_cancel_flag = cancel;
    f->present = present;
    return true;
}

bool ff_vive_csei_pack_fields(uint64_t job, uint64_t arrangement, uint64_t sampling,
                              uint64_t interpretation, uint64_t frame0)
{
    H2645SEIFramePacking *f = &csei_message(job)->sei->frame_packing;
    f->arrangement_type = arrangement;
    f->quincunx_sampling_flag = sampling;
    f->content_interpretation_type = interpretation;
    f->current_frame_is_frame0_flag = frame0;
    return true;
}

bool ff_vive_csei_pack_period(uint64_t job, uint64_t period)
{
    csei_message(job)->sei->frame_packing.arrangement_repetition_period = period;
    return true;
}

bool ff_vive_csei_transfer(uint64_t job, uint64_t value)
{
    H2645SEIAlternativeTransfer *t = &csei_message(job)->sei->alternative_transfer;
    t->preferred_transfer_characteristics = value;
    t->present = 1;
    return true;
}

bool ff_vive_csei_light(uint64_t job, uint64_t maximum, uint64_t average)
{
    H2645SEIContentLight *d = &csei_message(job)->sei->content_light;
    d->max_content_light_level = maximum;
    d->max_pic_average_light_level = average;
    d->present = 2;
    return true;
}

bool ff_vive_csei_primary(uint64_t job, uint64_t index, uint64_t x, uint64_t y)
{
    uint16_t *primary = csei_message(job)->sei->mastering_display.display_primaries[index];
    primary[0] = x;
    primary[1] = y;
    return true;
}

bool ff_vive_csei_mastering(uint64_t job, uint64_t x, uint64_t y, uint64_t maximum, uint64_t minimum)
{
    H2645SEIMasteringDisplay *d = &csei_message(job)->sei->mastering_display;
    d->white_point[0] = x;
    d->white_point[1] = y;
    d->max_luminance = maximum;
    d->min_luminance = minimum;
    d->present = 2;
    return true;
}

#define CSEI_FIELD(name, member) \
bool ff_vive_csei_##name(uint64_t job, uint64_t value) \
{ csei_message(job)->sei->member = value; return true; }
CSEI_FIELD(illumination, ambient_viewing_environment.ambient_illuminance)
CSEI_FIELD(ambient_x, ambient_viewing_environment.ambient_light_x)
CSEI_FIELD(ambient_y, ambient_viewing_environment.ambient_light_y)
CSEI_FIELD(grain_period, film_grain_characteristics->repetition_period)
CSEI_FIELD(grain_persistence, film_grain_characteristics->persistence_flag)
#undef CSEI_FIELD

bool ff_vive_csei_ambient_present(uint64_t job)
{
    csei_message(job)->sei->ambient_viewing_environment.present = 1;
    return true;
}

bool ff_vive_csei_drop_grain(uint64_t job)
{
    av_refstruct_unref(&csei_message(job)->sei->film_grain_characteristics);
    return true;
}

bool ff_vive_csei_new_grain(uint64_t job, uint64_t *status)
{
    H2645SEI *s = csei_message(job)->sei;
    s->film_grain_characteristics = av_refstruct_allocz(sizeof(*s->film_grain_characteristics));
    *status = s->film_grain_characteristics ? 0 : (int64_t)AVERROR(ENOMEM);
    return true;
}

bool ff_vive_csei_grain_model(uint64_t job, uint64_t model, uint64_t separate)
{
    H2645SEIFilmGrainCharacteristics *f = csei_message(job)->sei->film_grain_characteristics;
    f->model_id = model;
    f->separate_colour_description_present_flag = separate;
    return true;
}

bool ff_vive_csei_grain_colour(uint64_t job, uint64_t luma, uint64_t chroma, uint64_t full,
                               uint64_t primaries, uint64_t transfer, uint64_t matrix)
{
    H2645SEIFilmGrainCharacteristics *f = csei_message(job)->sei->film_grain_characteristics;
    f->bit_depth_luma = luma;
    f->bit_depth_chroma = chroma;
    f->full_range = full;
    f->color_primaries = primaries;
    f->transfer_characteristics = transfer;
    f->matrix_coeffs = matrix;
    return true;
}

bool ff_vive_csei_grain_blend(uint64_t job, uint64_t blend, uint64_t scale)
{
    H2645SEIFilmGrainCharacteristics *f = csei_message(job)->sei->film_grain_characteristics;
    f->blending_mode_id = blend;
    f->log2_scale_factor = scale;
    return true;
}

bool ff_vive_csei_grain_component(uint64_t job, uint64_t c, uint64_t present)
{
    csei_message(job)->sei->film_grain_characteristics->comp_model_present_flag[c] = present;
    return true;
}

bool ff_vive_csei_grain_counts(uint64_t job, uint64_t c, uint64_t intervals, uint64_t values)
{
    H2645SEIFilmGrainCharacteristics *f = csei_message(job)->sei->film_grain_characteristics;
    f->num_intensity_intervals[c] = intervals;
    f->num_model_values[c] = values;
    return true;
}

bool ff_vive_csei_grain_interval(uint64_t job, uint64_t c, uint64_t i, uint64_t low, uint64_t high)
{
    H2645SEIFilmGrainCharacteristics *f = csei_message(job)->sei->film_grain_characteristics;
    f->intensity_interval_lower_bound[c][i] = low;
    f->intensity_interval_upper_bound[c][i] = high;
    return true;
}

bool ff_vive_csei_grain_value(uint64_t job, uint64_t c, uint64_t i, uint64_t j, uint64_t value)
{
    csei_message(job)->sei->film_grain_characteristics->comp_model_value[c][i][j] = value;
    return true;
}

bool ff_vive_csei_grain_present(uint64_t job)
{
    csei_message(job)->sei->film_grain_characteristics->present = 1;
    return true;
}

int ff_h2645_sei_message_decode(H2645SEI *sei, enum SEIType type, enum AVCodecID codec,
                                GetBitContext *bits, GetByteContext *bytes, void *logctx)
{
    FFViveSEIMessage m = { sei, codec, bits, bytes, logctx };
    uint64_t status;
    if (!vive_h2645_sei_dispatch(bytes ? bytes->buffer : NULL, bytes ? bytestream2_get_bytes_left(bytes) : 0,
                                 (uintptr_t)&m, type, IS_H264(codec), IS_HEVC(codec), &status))
        return AVERROR_INVALIDDATA;
    return (int)status;
}

#include "context_adapter.h"
#include "output_adapter.h"
#include "frame_adapter.h"
