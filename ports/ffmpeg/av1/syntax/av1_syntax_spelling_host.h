/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "av1_syntax_spelling_api.h"
bool AV1_SYNTAX_STATE(uint64_t handle, uint64_t field, uint64_t row, uint64_t col, uint64_t *value)
{
    AV1SyntaxJob *j = (void *)(uintptr_t)handle;
    CodedBitstreamAV1Context *p = j->ctx->priv_data;
    switch (field) {
    case 0: *value = p->temporal_id; break;
    case 1: *value = p->spatial_id; break;
    case 2: *value = p->bit_depth; break;
    case 3: *value = p->num_planes; break;
    case 4: *value = p->seen_frame_header; break;
    case 5: *value = p->sequence_header->color_config.separate_uv_delta_q; break;
    case 6: *value = p->coded_lossless; break;
    case 7: *value = p->sequence_header->enable_cdef; break;
    case 8: *value = p->all_lossless; break;
    case 9: *value = p->sequence_header->enable_restoration; break;
    case 10: *value = p->sequence_header->use_128x128_superblock; break;
    case 11: *value = p->sequence_header->color_config.subsampling_x; break;
    case 12: *value = p->sequence_header->color_config.subsampling_y; break;
    case 13: *value = p->sequence_header->film_grain_params_present; break;
    case 14: *value = ((const AV1RawFrameHeader *)j->aux)->show_frame; break;
    case 15: *value = ((const AV1RawFrameHeader *)j->aux)->showable_frame; break;
    case 16: *value = ((const AV1RawFrameHeader *)j->aux)->frame_type; break;
    case 17: *value = p->sequence_header->color_config.mono_chrome; break;
    default: return false;
    }
    return true;
}
bool AV1_SYNTAX_UPDATE(uint64_t handle, uint64_t field, uint64_t value)
{
    AV1SyntaxJob *j = (void *)(uintptr_t)handle;
    CodedBitstreamAV1Context *p = j->ctx->priv_data;
    switch (field) {
    case 0: p->temporal_id = value; break;
    case 1: p->spatial_id = value; break;
    case 2: p->bit_depth = value; break;
    case 3: p->num_planes = value; break;
    case 4: p->seen_frame_header = value; break;
    default: return false;
    }
    return true;
}
bool AV1_SYNTAX_ALIGN(uint64_t handle, uint64_t *bits)
{
    AV1SyntaxJob *j = (void *)(uintptr_t)handle;
    if (j->gb) *bits = get_bits_count(j->gb);
#if CBS_WRITE
    else *bits = put_bits_count(j->pb);
#endif
    return true;
}
bool AV1_SYNTAX_SEQUENCE_CHILD(uint64_t handle, uint64_t child)
{
    AV1SyntaxJob *j = (void *)(uintptr_t)handle, sub = *j;
    AV1RawSequenceHeader *seq = j->record;
    if (child == 0) sub.record = &seq->timing_info;
    else if (child == 1) sub.record = &seq->decoder_model_info;
    else sub.record = &seq->color_config;
    bool ok = child == 0 ? VIVE_CBS_ROOT(av1_syntax_timing_info)((uintptr_t)&sub) :
              child == 1 ? VIVE_CBS_ROOT(av1_syntax_decoder_model_info)((uintptr_t)&sub) :
                           VIVE_CBS_ROOT(av1_syntax_color_config)((uintptr_t)&sub, seq->seq_profile);
    j->error = sub.error;
    return ok;
}
/* AV1's delta_q field has two distinct CBS trace names. */
static const struct { const char *coded, *delta; } av1_delta_names[] = {
    [77-77] = { "delta_q_y_dc.delta_coded", "delta_q_y_dc.delta_q" },
    [79-77] = { "delta_q_u_dc.delta_coded", "delta_q_u_dc.delta_q" },
    [80-77] = { "delta_q_u_ac.delta_coded", "delta_q_u_ac.delta_q" },
    [81-77] = { "delta_q_v_dc.delta_coded", "delta_q_v_dc.delta_q" },
    [82-77] = { "delta_q_v_ac.delta_coded", "delta_q_v_ac.delta_q" },
};
bool AV1_SYNTAX_DELTA_BIT(uint64_t handle, uint64_t field, uint64_t *out)
{
    AV1SyntaxJob *j = (void *)(uintptr_t)handle;
    const AV1SyntaxMember *m = &av1_syntax_members[field];
    const char *name = av1_delta_names[field-77].coded;
    uint32_t coded;
    int err;
    if (j->gb) {
        err = CBS_FUNC(read_unsigned)(j->ctx, j->gb, 1, name, NULL, &coded, 0, 1);
    } else {
#if CBS_WRITE
        coded = av1_syntax_load(av1_syntax_member(j, m, 0, 0), m->size, 1) != 0;
        err = CBS_FUNC(write_unsigned)(j->ctx, j->pb, 1, name, NULL, coded, 0, 1);
#else
        return false;
#endif
    }
    if (!av1_syntax_status(j, err)) return false;
    *out = coded;
    return true;
}

bool AV1_SYNTAX_DELTA_VALUE(uint64_t handle, uint64_t field, uint64_t *out)
{
    AV1SyntaxJob *j = (void *)(uintptr_t)handle;
    const AV1SyntaxMember *m = &av1_syntax_members[field];
    const char *name = av1_delta_names[field-77].delta;
    void *p = av1_syntax_member(j, m, 0, 0);
    int32_t delta;
    int err;
    if (j->gb) {
        err = CBS_FUNC(read_signed)(j->ctx, j->gb, 7, name, NULL, &delta, -64, 63);
        if (err >= 0) av1_syntax_store(p, m->size, delta);
    } else {
#if CBS_WRITE
        delta = av1_syntax_load(p, m->size, 1);
        err = CBS_FUNC(write_signed)(j->ctx, j->pb, 7, name, NULL, delta, -64, 63);
#else
        return false;
#endif
    }
    if (!av1_syntax_status(j, err)) return false;
    *out = delta;
    return true;
}
