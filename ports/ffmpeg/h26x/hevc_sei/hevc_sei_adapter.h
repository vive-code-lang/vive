/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_hevc_sei.h>

typedef struct HSEIMessage {
    const uint8_t *base;
    GetBitContext bits;
    GetByteContext bytes;
    HEVCSEI *sei;
    const HEVCParamSets *ps;
    void *logctx;
} HSEIMessage;

static HSEIMessage *hsei_message(uint64_t job)
{
    return (HSEIMessage *)(uintptr_t)job;
}

bool ff_vive_hsei_begin(uint64_t job, uint64_t at, uint64_t size)
{
    HSEIMessage *m = hsei_message(job);
    bytestream2_init(&m->bytes, m->base + at, size);
    return init_get_bits8(&m->bits, m->base + at, size) >= 0;
}

bool ff_vive_hsei_bits(uint64_t job, uint64_t width, uint64_t *value)
{
    *value = get_bits_long(&hsei_message(job)->bits, width);
    return true;
}

bool ff_vive_hsei_wide(uint64_t job, uint64_t width, uint64_t *value)
{
    *value = get_bits64(&hsei_message(job)->bits, width);
    return true;
}

#define HSEI_READER(name, reader) \
bool ff_vive_hsei_##name(uint64_t job, uint64_t *value) \
{ \
    *value = (int64_t)reader(&hsei_message(job)->bits); \
    return true; \
}
HSEI_READER(ue, get_ue_golomb)
HSEI_READER(ue_long, get_ue_golomb_long)
HSEI_READER(se, get_se_golomb)
#undef HSEI_READER

bool ff_vive_hsei_sps(uint64_t job, uint64_t *present, uint64_t *timing)
{
    HSEIMessage *m = hsei_message(job);
    const HEVCSPS *sps = m->ps->sps_list[m->sei->active_seq_parameter_set_id];
    *present = !!sps;
    *timing = sps ? sps->vui.frame_field_info_present_flag : 0;
    return true;
}

bool ff_vive_hsei_hash(uint64_t job, uint64_t offset, uint64_t size)
{
    HSEIMessage *m = hsei_message(job);
    m->sei->picture_hash.is_md5 = 1;
    memcpy(m->sei->picture_hash.md5, m->base + offset, size);
    return true;
}

bool ff_vive_hsei_common(uint64_t job, uint64_t type, uint64_t *status)
{
    HSEIMessage *m = hsei_message(job);
    *status = (int64_t)ff_h2645_sei_message_decode(&m->sei->common, type,
                          AV_CODEC_ID_HEVC, &m->bits, &m->bytes, m->logctx);
    return true;
}

bool ff_vive_hsei_log(uint64_t job, uint64_t event, uint64_t value)
{
    void *ctx = hsei_message(job)->logctx;
    switch (event) {
    case 0: av_log(ctx, AV_LOG_DEBUG, "Decoding SEI\n"); break;
    case 1: av_log(ctx, AV_LOG_ERROR, "num_sps_ids_minus1 %d invalid\n", (int)value); break;
    case 2: av_log(ctx, AV_LOG_ERROR, "active_parameter_set_id %d invalid\n", (int)value); break;
    case 3: av_log(ctx, AV_LOG_DEBUG, "Skipped PREFIX SEI %d\n", (int)value); break;
    case 4: av_log(ctx, AV_LOG_DEBUG, "Skipped SUFFIX SEI %d\n", (int)value); break;
    }
    return true;
}

bool ff_vive_hsei_picture(uint64_t job, uint64_t value)
{
    HSEIMessage *m = hsei_message(job);
    m->sei->picture_timing.picture_struct = value;
    switch (value) {
    case AV_PICTURE_STRUCTURE_TOP_FIELD: av_log(m->logctx, AV_LOG_DEBUG, "TOP Field\n"); break;
    case AV_PICTURE_STRUCTURE_BOTTOM_FIELD: av_log(m->logctx, AV_LOG_DEBUG, "BOTTOM Field\n"); break;
    case HEVC_SEI_PIC_STRUCT_FRAME_DOUBLING: av_log(m->logctx, AV_LOG_DEBUG, "Frame/Field Doubling\n"); break;
    case HEVC_SEI_PIC_STRUCT_FRAME_TRIPLING: av_log(m->logctx, AV_LOG_DEBUG, "Frame/Field Tripling\n"); break;
    }
    return true;
}

bool ff_vive_hsei_active(uint64_t job, uint64_t id)
{
    hsei_message(job)->sei->active_seq_parameter_set_id = id;
    return true;
}

bool ff_vive_hsei_recovery(uint64_t job, uint64_t count, uint64_t exact, uint64_t broken)
{
    HEVCSEIRecoveryPoint *r = &hsei_message(job)->sei->recovery_point;
    r->recovery_poc_cnt = count;
    r->exact_match_flag = exact;
    r->broken_link_flag = broken;
    r->has_recovery_poc = 1;
    return true;
}

#define HSEI_SET(name, member) \
bool ff_vive_hsei_##name(uint64_t job, uint64_t value) \
{ hsei_message(job)->sei->member = value; return true; }
#define HSEI_SET_SLOT(name, member) \
bool ff_vive_hsei_##name(uint64_t job, uint64_t i, uint64_t value) \
{ hsei_message(job)->sei->member[i] = value; return true; }
#define HSEI_CLOCK(field) HSEI_SET(field, timecode.field)
#define HSEI_DISPLAY(field) HSEI_SET(field, tdrdi.field)
#define HSEI_CLOCK_ELEMENT(field) HSEI_SET_SLOT(field, timecode.field)
#define HSEI_DISPLAY_ELEMENT(field) HSEI_SET_SLOT(field, tdrdi.field)
HSEI_CLOCK_VALUES(HSEI_CLOCK)
HSEI_DISPLAY_VALUES(HSEI_DISPLAY)
HSEI_CLOCK_SLOTS(HSEI_CLOCK_ELEMENT)
HSEI_DISPLAY_SLOTS(HSEI_DISPLAY_ELEMENT)
HSEI_SET(timecode_present, timecode.present)
HSEI_SET(display_present, tdrdi.present)
#undef HSEI_CLOCK
#undef HSEI_DISPLAY
#undef HSEI_CLOCK_ELEMENT
#undef HSEI_DISPLAY_ELEMENT
#undef HSEI_SET
#undef HSEI_SET_SLOT

int ff_hevc_decode_nal_sei(GetBitContext *gb, void *logctx, HEVCSEI *sei,
                           const HEVCParamSets *ps, enum HEVCNALUnitType type)
{
    HSEIMessage m = { .base = gb->buffer + get_bits_count(gb)/8, .logctx = logctx, .ps = ps, .sei = sei };
    uint64_t status;
    av_assert1(get_bits_count(gb) % 8 == 0);
    if (!vive_hevc_sei_decode(m.base, get_bits_left(gb)/8, (uintptr_t)&m, type, &status))
        return AVERROR_INVALIDDATA;
    return (int)status;
}
