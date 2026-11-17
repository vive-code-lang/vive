/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FFPROBE_VIVE_SIDEDATA_EVENTS_ADAPTER_H
#define FFPROBE_VIVE_SIDEDATA_EVENTS_ADAPTER_H
#include <sidedata_api.h>
#include <output_adapter.h>

typedef struct FFViveSide {
    AVTextFormatContext *out;
    const AVCodecParameters *par;
    const AVStream *stream;
    SectionID packet_section;
    AVBPrint buf;
    char timecode[AV_TIMECODE_STR_SIZE];
} FFViveSide;

static FFViveSide *ff_side(uint64_t job) { return (FFViveSide *)(uintptr_t)job; }

static SectionID ff_side_role(FFViveSide *p, uint64_t role)
{
    static const SectionID ids[] = {
        SECTION_ID_FRAME_SIDE_DATA_LIST, SECTION_ID_FRAME_SIDE_DATA,
        SECTION_ID_FRAME_SIDE_DATA_TIMECODE_LIST, SECTION_ID_FRAME_SIDE_DATA_TIMECODE,
        SECTION_ID_FRAME_SIDE_DATA_COMPONENT_LIST, SECTION_ID_FRAME_SIDE_DATA_COMPONENT,
        SECTION_ID_FRAME_SIDE_DATA_PIECE_LIST, SECTION_ID_FRAME_SIDE_DATA_PIECE,
    };
    return role ? ids[role-1] : p->packet_section;
}

bool ff_vive_side_open(uint64_t job, uint64_t role, uint64_t data)
{
    FFViveSide *p = ff_side(job);
    avtext_print_section_header(p->out, (const void *)(uintptr_t)data, ff_side_role(p, role));
    return true;
}
bool ff_vive_side_label(uint64_t job, uint64_t role, const uint8_t *label, size_t size)
{ return ff_vive_side_open(job, role, (uintptr_t)label); }
bool ff_vive_side_end(uint64_t job) { avtext_print_section_footer(ff_side(job)->out); return true; }
bool ff_vive_side_clear(uint64_t job) { av_bprint_clear(&ff_side(job)->buf); return true; }
bool ff_vive_side_append(uint64_t job, const uint8_t *chars, size_t size)
{ av_bprint_append_data(&ff_side(job)->buf, (const char *)chars, size); return true; }
bool ff_vive_side_append_int(uint64_t job, uint64_t value)
{ av_bprintf(&ff_side(job)->buf, "%" PRId64, (int64_t)value); return true; }
bool ff_vive_side_append_uint(uint64_t job, uint64_t value)
{ av_bprintf(&ff_side(job)->buf, "%" PRIu64, value); return true; }
bool ff_vive_side_append_ratio(uint64_t job, uint64_t n, uint64_t d)
{ av_bprintf(&ff_side(job)->buf, "%d/%d", (int)n, (int)d); return true; }
bool ff_vive_side_text(uint64_t job, uint64_t *text)
{ *text = (uintptr_t)ff_side(job)->buf.str; return true; }
bool ff_vive_side_append_offset(uint64_t job, uint64_t value)
{ av_bprintf(&ff_side(job)->buf, "%08x", (unsigned)value); return true; }
bool ff_vive_side_append_matrix_int(uint64_t job, uint64_t value)
{ av_bprintf(&ff_side(job)->buf, " %11d", (int32_t)value); return true; }

bool ff_vive_side_integer_at(uint64_t base, uint64_t index, uint64_t width, uint64_t sign, uint64_t *out)
{
    const uint8_t *p = (const uint8_t *)(uintptr_t)base + index * width;
    /* These are native libavutil structures, not serialized media. */
    switch (width) {
    case 1: *out = sign ? (uint64_t)(int64_t)(int8_t)*p : *p; break;
    case 2: { uint16_t v; memcpy(&v,p,2); *out = sign ? (uint64_t)(int64_t)(int16_t)v : v; break; }
    case 4: { uint32_t v; memcpy(&v,p,4); *out = sign ? (uint64_t)(int64_t)(int32_t)v : v; break; }
    case 8: memcpy(out,p,8); break;
    default: return false;
    }
    return true;
}

bool ff_vive_side_ratio_at(uint64_t base, uint64_t index, uint64_t *n, uint64_t *d)
{
    AVRational q = ((const AVRational *)(uintptr_t)base)[index];
    *n = q.num; *d = q.den; return true;
}
#endif
