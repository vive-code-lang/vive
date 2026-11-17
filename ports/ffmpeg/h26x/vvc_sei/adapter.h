/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_vvc_sei.h"

typedef struct VVCSEICall {
    VVCSEI *state;
    const VVCSEI *source;
    const H266RawSEI *raw;
    const VVCFrameContext *frame;
    const void *payload;
    const uint8_t *data;
} VVCSEICall;

typedef uint64_t VWord;
static inline VVCSEICall *vsei_call(VWord job) { return (VVCSEICall *)(uintptr_t)job; }
static inline const SEIRawFilmGrainCharacteristics *vsei_raw_grain(VWord job) { return vsei_call(job)->payload; }
static inline H2645SEIFilmGrainCharacteristics *vsei_grain(VWord job) { return vsei_call(job)->state->common.film_grain_characteristics; }

bool ff_vive_vsei_select(VWord job, VWord index, VWord *kind)
{
    const SEIRawMessage *m = &vsei_call(job)->raw->message_list.messages[index];
    vsei_call(job)->payload = m->payload;
    *kind = m->payload_type;
    return true;
}
bool ff_vive_vsei_release_grain(VWord job)
{
    av_refstruct_unref(&vsei_call(job)->state->common.film_grain_characteristics);
    return true;
}
bool ff_vive_vsei_allocate_grain(VWord job, VWord *ok)
{
    H2645SEI *c = &vsei_call(job)->state->common;
    c->film_grain_characteristics = av_refstruct_allocz(sizeof(*c->film_grain_characteristics));
    *ok = c->film_grain_characteristics != NULL;
    return true;
}
bool ff_vive_vsei_grain_flags(VWord job, VWord *cancel, VWord *separate)
{
    const SEIRawFilmGrainCharacteristics *s = vsei_raw_grain(job);
    *cancel = s->fg_characteristics_cancel_flag;
    *separate = s->fg_separate_colour_description_present_flag;
    return true;
}
bool ff_vive_vsei_grain_present(VWord job, VWord present)
{
    vsei_grain(job)->present = present;
    return true;
}
bool ff_vive_vsei_grain_model(VWord job)
{
    const SEIRawFilmGrainCharacteristics *s = vsei_raw_grain(job);
    H2645SEIFilmGrainCharacteristics *h = vsei_grain(job);
    h->model_id = s->fg_model_id;
    h->separate_colour_description_present_flag = s->fg_separate_colour_description_present_flag;
    return true;
}
bool ff_vive_vsei_explicit_colour(VWord job, VWord *y, VWord *uv)
{
    H2645SEIFilmGrainCharacteristics *h = vsei_grain(job);
    const SEIRawFilmGrainCharacteristics *s = vsei_raw_grain(job);
    *y = s->fg_bit_depth_luma_minus8;
    *uv = s->fg_bit_depth_chroma_minus8;
    h->full_range = s->fg_full_range_flag;
    h->color_primaries = s->fg_colour_primaries;
    h->transfer_characteristics = s->fg_transfer_characteristics;
    h->matrix_coeffs = s->fg_matrix_coeffs;
    return true;
}
bool ff_vive_vsei_sequence_colour(VWord job, VWord *present, VWord *depth)
{
    H2645SEIFilmGrainCharacteristics *h = vsei_grain(job);
    const VVCSPS *s = vsei_call(job)->frame->ps.sps;
    *present = s != NULL;
    *depth = 0;
    if (s) {
        *depth = s->bit_depth;
        h->full_range = s->r->vui.vui_full_range_flag;
        h->color_primaries = s->r->vui.vui_colour_primaries;
        h->transfer_characteristics = s->r->vui.vui_transfer_characteristics;
        h->matrix_coeffs = s->r->vui.vui_matrix_coeffs;
    }
    return true;
}
bool ff_vive_vsei_grain_depths(VWord job, VWord y, VWord uv)
{
    vsei_grain(job)->bit_depth_luma = y;
    vsei_grain(job)->bit_depth_chroma = uv;
    return true;
}
bool ff_vive_vsei_grain_scaling(VWord job)
{
    vsei_grain(job)->blending_mode_id = vsei_raw_grain(job)->fg_blending_mode_id;
    vsei_grain(job)->log2_scale_factor = vsei_raw_grain(job)->fg_log2_scale_factor;
    return true;
}
bool ff_vive_vsei_grain_component(VWord job, VWord c, VWord *active)
{
    *active = vsei_raw_grain(job)->fg_comp_model_present_flag[c];
    vsei_grain(job)->comp_model_present_flag[c] = *active;
    return true;
}
bool ff_vive_vsei_grain_dimensions(VWord job, VWord c, VWord *intervals, VWord *values)
{
    *intervals = vsei_raw_grain(job)->fg_num_intensity_intervals_minus1[c];
    *values = vsei_raw_grain(job)->fg_num_model_values_minus1[c];
    return true;
}
bool ff_vive_vsei_grain_counts(VWord job, VWord c, VWord intervals, VWord values)
{
    vsei_grain(job)->num_intensity_intervals[c] = intervals;
    vsei_grain(job)->num_model_values[c] = values;
    return true;
}
bool ff_vive_vsei_grain_interval(VWord job, VWord c, VWord i, VWord values)
{
    H2645SEIFilmGrainCharacteristics *h = vsei_grain(job);
    const SEIRawFilmGrainCharacteristics *s = vsei_raw_grain(job);
    h->intensity_interval_lower_bound[c][i] = s->fg_intensity_interval_lower_bound[c][i];
    h->intensity_interval_upper_bound[c][i] = s->fg_intensity_interval_upper_bound[c][i];
    memcpy(h->comp_model_value[c][i], s->fg_comp_model_value[c][i], values * sizeof(int16_t));
    return true;
}
bool ff_vive_vsei_grain_persistence(VWord job)
{
    vsei_grain(job)->persistence_flag = vsei_raw_grain(job)->fg_characteristics_persistence_flag;
    return true;
}
bool ff_vive_vsei_hash_header(VWord job, VWord *kind)
{
    const SEIRawDecodedPictureHash *s = vsei_call(job)->payload;
    H274SEIPictureHash *h = &vsei_call(job)->state->picture_hash;
    *kind = h->hash_type = s->dph_sei_hash_type;
    h->present = 1;
    return true;
}
#define VSEI_HASH_COPY(name, field) \
    bool ff_vive_vsei_hash_##name(VWord job) { \
        const SEIRawDecodedPictureHash *s = vsei_call(job)->payload; \
        H274SEIPictureHash *h = &vsei_call(job)->state->picture_hash; \
        memcpy(h->field, s->dph_sei_picture_##field, sizeof(h->field)); \
        return true; \
    }
VSEI_HASH_COPY(md5, md5)
VSEI_HASH_COPY(crc, crc)
VSEI_HASH_COPY(sum, checksum)
#undef VSEI_HASH_COPY
bool ff_vive_vsei_orientation(VWord job, VWord *cancel, VWord *transform)
{
    const SEIRawDisplayOrientation *s = vsei_call(job)->payload;
    *cancel = s->display_orientation_cancel_flag;
    *transform = s->display_orientation_transform_type;
    return true;
}
bool ff_vive_vsei_orientation_present(VWord job, VWord present)
{
    vsei_call(job)->state->common.display_orientation.present = present;
    return true;
}
bool ff_vive_vsei_orientation_values(VWord job, VWord hflip, VWord vflip, VWord rotation)
{
    H2645SEIDisplayOrientation *h = &vsei_call(job)->state->common.display_orientation;
    h->hflip = hflip;
    h->vflip = vflip;
    h->anticlockwise_rotation = rotation;
    return true;
}
bool ff_vive_vsei_light(VWord job)
{
    const SEIRawContentLightLevelInfo *s = vsei_call(job)->payload;
    H2645SEIContentLight *h = &vsei_call(job)->state->common.content_light;
    h->present = 1;
    h->max_content_light_level = s->max_content_light_level;
    h->max_pic_average_light_level = s->max_pic_average_light_level;
    return true;
}
bool ff_vive_vsei_field(VWord job, VWord *field, VWord *bottom, VWord *periods, VWord *scan, VWord *duplicate)
{
    const SEIRawFrameFieldInformation *s = vsei_call(job)->payload;
    *field = s->ffi_field_pic_flag;
    *bottom = s->ffi_bottom_field_flag;
    *periods = s->ffi_display_elemental_periods_minus1;
    *scan = s->ffi_source_scan_type;
    *duplicate = s->ffi_duplicate_flag;
    return true;
}
bool ff_vive_vsei_mark_field(VWord job, VWord scan, VWord duplicate)
{
    H274SEIFrameFieldInfo *h = &vsei_call(job)->state->frame_field_info;
    h->present = 1;
    h->source_scan_type = scan;
    h->duplicate_flag = duplicate;
    return true;
}
bool ff_vive_vsei_field_parity(VWord job, VWord bottom)
{
    vsei_call(job)->state->frame_field_info.picture_struct = bottom ? AV_PICTURE_STRUCTURE_BOTTOM_FIELD : AV_PICTURE_STRUCTURE_TOP_FIELD;
    return true;
}
bool ff_vive_vsei_field_periods(VWord job, VWord value)
{
    vsei_call(job)->state->frame_field_info.display_elemental_periods = value;
    return true;
}
bool ff_vive_vsei_ambient(VWord job)
{
    const SEIRawAmbientViewingEnvironment *s = vsei_call(job)->payload;
    H2645SEIAmbientViewingEnvironment *h = &vsei_call(job)->state->common.ambient_viewing_environment;
    h->present = 1;
    h->ambient_illuminance = s->ambient_illuminance;
    h->ambient_light_x = s->ambient_light_x;
    h->ambient_light_y = s->ambient_light_y;
    return true;
}
bool ff_vive_vsei_mastering_primary(VWord job, VWord i)
{
    const SEIRawMasteringDisplayColourVolume *s = vsei_call(job)->payload;
    H2645SEIMasteringDisplay *h = &vsei_call(job)->state->common.mastering_display;
    h->display_primaries[i][0] = s->display_primaries_x[i];
    h->display_primaries[i][1] = s->display_primaries_y[i];
    return true;
}
bool ff_vive_vsei_mastering_limits(VWord job)
{
    const SEIRawMasteringDisplayColourVolume *s = vsei_call(job)->payload;
    H2645SEIMasteringDisplay *h = &vsei_call(job)->state->common.mastering_display;
    h->present = 1;
    h->white_point[0] = s->white_point_x;
    h->white_point[1] = s->white_point_y;
    h->max_luminance = s->max_display_mastering_luminance;
    h->min_luminance = s->min_display_mastering_luminance;
    return true;
}
bool ff_vive_vsei_registered_bytes(VWord job, VWord *country, VWord *length)
{
    const SEIRawUserDataRegistered *s = vsei_call(job)->payload;
    *country = s->itu_t_t35_country_code;
    *length = s->data_length;
    vsei_call(job)->data = s->data_ref;
    return true;
}
bool ff_vive_vsei_unregistered_bytes(VWord job, VWord *length)
{
    const SEIRawUserDataUnregistered *s = vsei_call(job)->payload;
    *length = s->data_length;
    vsei_call(job)->data = s->data_ref;
    return true;
}
bool ff_vive_vsei_shared_user_data(VWord job, VWord kind, VWord size, VWord *status)
{
    VVCSEICall *call = vsei_call(job);
    GetByteContext gbc;
    bytestream2_init(&gbc, call->data, size);
    *status = ff_h2645_sei_message_decode(&call->state->common, kind, AV_CODEC_ID_VVC, NULL, &gbc, call->frame->log_ctx);
    return true;
}
static const char *vsei_nal_name(VWord job)
{
    return vsei_call(job)->raw->nal_unit_header.nal_unit_type == VVC_PREFIX_SEI_NUT ? "PREFIX" : "SUFFIX";
}
bool ff_vive_vsei_log_sps(VWord job)
{
    av_log(vsei_call(job)->frame->log_ctx, AV_LOG_ERROR, "No active SPS for film_grain_characteristics.\n");
    return true;
}
bool ff_vive_vsei_log_skipped(VWord job, VWord kind)
{
    av_log(vsei_call(job)->frame->log_ctx, AV_LOG_DEBUG, "Skipped %s SEI %d\n", vsei_nal_name(job), (int)kind);
    return true;
}
bool ff_vive_vsei_log_invalid(VWord job, VWord kind, VWord err)
{
    av_log(vsei_call(job)->frame->log_ctx, AV_LOG_WARNING, "Failure to parse %s SEI %d: %s\n",
           vsei_nal_name(job), (int)kind, av_err2str((int)err));
    return true;
}
bool ff_vive_vsei_clear(VWord job)
{
    vsei_call(job)->state->picture_hash.present = 0;
    vsei_call(job)->state->frame_field_info.present = 0;
    return true;
}
bool ff_vive_vsei_replace_common(VWord job, VWord *status)
{
    *status = ff_h2645_sei_ctx_replace(&vsei_call(job)->state->common, &vsei_call(job)->source->common);
    return true;
}
bool ff_vive_vsei_reset_common(VWord job)
{
    ff_h2645_sei_reset(&vsei_call(job)->state->common);
    return true;
}

int ff_vvc_sei_decode(VVCSEI *s, const H266RawSEI *raw, const VVCFrameContext *fc)
{
    VVCSEICall call = { .state = s, .raw = raw, .frame = fc };
    VWord status;
    return vive_vvc_sei_decode((uintptr_t)&call, raw != NULL, raw ? raw->message_list.nb_messages : 0,
                               AVERROR_INVALIDDATA, AVERROR(ENOMEM), &status) ? (int)status : AVERROR_INVALIDDATA;
}
int ff_vvc_sei_replace(VVCSEI *dst, const VVCSEI *src)
{
    VVCSEICall call = { .state = dst, .source = src };
    VWord status;
    return vive_vvc_sei_replace((uintptr_t)&call, &status) ? (int)status : AVERROR_INVALIDDATA;
}
void ff_vvc_sei_reset(VVCSEI *s)
{
    VVCSEICall call = { .state = s };
    vive_vvc_sei_reset((uintptr_t)&call);
}
