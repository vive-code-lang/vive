/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "av1_frame_api.h"

static inline AV1DecContext *vive_av1_context(uint64_t job)
{
    return (AV1DecContext *)(uintptr_t)job;
}

bool ff_vive_av1_motion_flags(uint64_t job, uint64_t ref, uint64_t *global, uint64_t *rot, uint64_t *translation)
{
    const AV1RawFrameHeader *h = vive_av1_context(job)->raw_frame_header;
    *global = h->is_global[ref];
    *rot = h->is_rot_zoom[ref];
    *translation = h->is_translation[ref];
    return true;
}

bool ff_vive_av1_motion_wire(uint64_t job, uint64_t ref, uint64_t idx, uint64_t *encoded)
{
    *encoded = vive_av1_context(job)->raw_frame_header->gm_params[ref][idx];
    return true;
}

bool ff_vive_av1_motion_prior(uint64_t job, uint64_t prior, uint64_t ref, uint64_t idx, uint64_t *value)
{
    *value = vive_av1_context(job)->ref[prior].gm_params[ref][idx];
    return true;
}

bool ff_vive_av1_motion_store(uint64_t job, uint64_t ref, uint64_t mode, uint64_t a, uint64_t b, uint64_t c,
                              uint64_t d, uint64_t e, uint64_t f)
{
    AV1Frame *frame = &vive_av1_context(job)->cur_frame;
    const int32_t params[] = {a, b, c, d, e, f};
    frame->gm_type[ref] = mode;
    memcpy(frame->gm_params[ref], params, sizeof(params));
    return true;
}

bool ff_vive_av1_motion_invalid(uint64_t job, uint64_t ref, uint64_t invalid)
{
    vive_av1_context(job)->cur_frame.gm_invalid[ref] = invalid;
    return true;
}

bool ff_vive_av1_header_ref(uint64_t job, uint64_t i, uint64_t *ref)
{
    *ref = vive_av1_context(job)->raw_frame_header->ref_frame_idx[i];
    return true;
}

bool ff_vive_av1_saved_order(uint64_t job, uint64_t ref, uint64_t *hint, uint64_t *present, uint64_t *frame_hint)
{
    const AV1Frame *f = &vive_av1_context(job)->ref[ref];
    *hint = f->order_hint;
    *present = !!f->raw_frame_header;
    *frame_hint = f->raw_frame_header ? f->raw_frame_header->order_hint : 0;
    return true;
}

bool ff_vive_av1_store_order(uint64_t job, uint64_t i, uint64_t hint, uint64_t bias)
{
    AV1Frame *f = &vive_av1_context(job)->cur_frame;
    f->order_hints[i + AV1_REF_FRAME_LAST] = hint;
    f->ref_frame_sign_bias[i + AV1_REF_FRAME_LAST] = bias;
    return true;
}

bool ff_vive_av1_store_skip(uint64_t job, uint64_t first, uint64_t second)
{
    uint8_t *indices = vive_av1_context(job)->cur_frame.skip_mode_frame_idx;
    indices[0] = first;
    indices[1] = second;
    return true;
}

bool ff_vive_av1_segment(uint64_t job, uint64_t i, uint64_t *active, uint64_t *delta)
{
    const AV1RawFrameHeader *h = vive_av1_context(job)->raw_frame_header;
    *active = h->feature_enabled[i][AV1_SEG_LVL_ALT_Q];
    *delta = h->feature_value[i][AV1_SEG_LVL_ALT_Q];
    return true;
}

bool ff_vive_av1_grain_copy(uint64_t job, uint64_t index)
{
    AV1DecContext *s = vive_av1_context(job);
    s->cur_frame.film_grain = index == AV1_NUM_REF_FRAMES ? s->raw_frame_header->film_grain
                                                          : s->ref[index].film_grain;
    return true;
}

bool ff_vive_av1_grain_seed(uint64_t job, uint64_t seed)
{
    vive_av1_context(job)->cur_frame.film_grain.grain_seed = seed;
    return true;
}

bool ff_vive_av1_store_frame(uint64_t job, uint64_t order, uint64_t lossless, uint64_t integer)
{
    AV1Frame *f = &vive_av1_context(job)->cur_frame;
    f->order_hint = order;
    f->coded_lossless = lossless;
    f->force_integer_mv = integer;
    return true;
}

static void av1_derive_frame(AV1DecContext *s)
{
    const AV1RawFrameHeader *h = s->raw_frame_header;
    const AV1RawFilmGrainParams *g = &h->film_grain;
    vive_av1_derive_prediction((uintptr_t)s, h->frame_type, h->primary_ref_frame, h->allow_high_precision_mv,
                               h->order_hint, s->raw_seq->order_hint_bits_minus_1, s->raw_seq->enable_order_hint,
                               h->reference_select, h->base_q_idx, h->delta_q_y_dc, h->delta_q_u_dc, h->delta_q_u_ac,
                               h->delta_q_v_dc, h->delta_q_v_ac, g->apply_grain, g->update_grain,
                               g->film_grain_params_ref_idx, g->grain_seed, h->force_integer_mv);
}

bool ff_vive_av1_tile(uint64_t job, uint64_t n, uint64_t offset, uint64_t size, uint64_t row, uint64_t col)
{
    vive_av1_context(job)->tile_group_info[n] = (TileGroupInfo){.tile_offset = offset, .tile_size = size,
                                                                .tile_row = row, .tile_column = col};
    return true;
}

static int av1_read_tiles(AV1DecContext *s, const AV1RawTileGroup *g)
{
    const AV1RawFrameHeader *h = s->raw_frame_header;
    uint64_t status;
    s->tg_start = g->tg_start;
    s->tg_end = g->tg_end;
    return vive_av1_tiles((uintptr_t)s, g->tile_data.data, g->tile_data.data_size, h->tile_cols,
                          h->tile_size_bytes_minus1 + 1, g->tg_start, g->tg_end, AVERROR_INVALIDDATA, &status)
        ? (int)status : AVERROR_INVALIDDATA;
}
