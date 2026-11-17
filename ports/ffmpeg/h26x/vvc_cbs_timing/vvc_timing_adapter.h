/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_TIMING_ADAPTER_H
#define VIVE_VVC_TIMING_ADAPTER_H
#include <syntax_field.h>
#include <syntax_member.h>
#include <vive_vvc_cbs_timing.h>

#define VVT_MEMBER0(name, type, label) [VVT_##name] = FFV_CBS_MEMBER0(type, name, label),
#define VVT_MEMBER1(name, type, label) [VVT_##name] = FFV_CBS_MEMBER1(type, name, label),
#define VVT_MEMBER2(n,t,l) [VVT_##n] = FFV_CBS_MEMBER2(t,n,l),
static const FFViveCBSMember vvt_members[] = {
#include <vvc_timing_members.inc>
};
#undef VVT_MEMBER0
#undef VVT_MEMBER1
#undef VVT_MEMBER2

static FFViveCBSSyntax *vvt(uint64_t h) { return (FFViveCBSSyntax *)(uintptr_t)h; }
static H266RawExtensionData *vvt_ext(uint64_t o) { return (H266RawExtensionData *)(uintptr_t)o; }

bool ff_vvt_field(uint64_t h, uint64_t object, uint64_t tag, uint64_t i, uint64_t j, uint64_t encoding,
                     uint64_t width, uint64_t lo, uint64_t hi, uint64_t *out)
{
    const FFViveCBSMember *f = &vvt_members[tag];
    void *ptr = (uint8_t *)(uintptr_t)object + f->offset + i * f->stride[0] + j * f->stride[1];
    int subs[] = {f->stride[1] ? 2 : 1, i, j};
    FFViveCBSSyntax *io = vvt(h);
    if (encoding == 6) {
        *out = ffv_cbs_member_load(ptr, f);
        return true;
    }
    int64_t value = io->gb ? 0 : ffv_cbs_member_load(ptr, f);
    if (!ffv_cbs_syntax_field(io, encoding, width, f->label, f->stride[0] ? subs : NULL,
                              lo, hi, &value))
        return false;
    if (io->gb)
        ffv_cbs_member_store(ptr, f, value);
    *out = value;
    return true;
}

bool ff_vvt_bank(uint64_t object, uint64_t vcl, uint64_t *layer)
{
    H266RawOlsTimingHrdParameters *ols = (H266RawOlsTimingHrdParameters *)(uintptr_t)object;
    *layer = vcl ? (uintptr_t)&ols->vcl_sub_layer_hrd_parameters : (uintptr_t)&ols->nal_sub_layer_hrd_parameters;
    return true;
}
bool ff_vvt_colour(uint64_t h, uint64_t field, uint64_t value)
{
    static const char *const names[] = {"vui_colour_primaries", "vui_transfer_characteristics", "vui_matrix_coeffs"};
    av_log(vvt(h)->ctx->log_ctx, AV_LOG_DEBUG, "%s == %d \n", names[field], (int)value);
    return true;
}
bool ff_vvt_chroma_error(uint64_t h, uint64_t chroma)
{
    av_log(vvt(h)->ctx->log_ctx, AV_LOG_ERROR, "chroma_format_idc == %d,"
           "vui_chroma_loc_info_present_flag can't not be true", (int)chroma);
    vvt(h)->error = AVERROR_INVALIDDATA;
    return true;
}
bool ff_vvt_cursor(uint64_t h, uint64_t *pos)
{
    FFViveCBSSyntax *s = vvt(h);
    *pos = s->gb ? get_bits_count(s->gb) : put_bits_count(s->pb);
    return true;
}
bool ff_vvt_extension(uint64_t object, uint64_t *address)
{
    *address = (uintptr_t)&((H266RawVUI *)(uintptr_t)object)->extension_data;
    return true;
}
bool ff_vvt_ext_size(uint64_t h, uint64_t object, uint64_t *bits, uint64_t *reading)
{
    *reading = vvt(h)->gb != NULL;
    *bits = *reading ? 0 : vvt_ext(object)->bit_length;
    return true;
}
bool ff_vvt_ext_present(uint64_t h, uint64_t bytes, uint64_t pos, uint64_t *present)
{
    *present = ff_cbs_h2645_payload_extension_present(vvt(h)->gb, bytes, pos);
    return true;
}
bool ff_vvt_peek(uint64_t h, uint64_t skip, uint64_t width, uint64_t *bits)
{
    GetBitContext tail = *vvt(h)->gb;
    skip_bits_long(&tail, skip);
    *bits = get_bits(&tail, width);
    return true;
}
bool ff_vvt_tail_error(uint64_t h) { vvt(h)->error = AVERROR_INVALIDDATA; return true; }
bool ff_vvt_alloc(uint64_t h, uint64_t object, uint64_t bits, uint64_t bytes)
{
    H266RawExtensionData *e = vvt_ext(object);
    e->bit_length = bits;
    e->data_ref = av_buffer_allocz(bytes + AV_INPUT_BUFFER_PADDING_SIZE);
    if (!e->data_ref) { vvt(h)->error = AVERROR(ENOMEM); return false; }
    e->data = e->data_ref->data;
    return true;
}
bool ff_vvt_payload_byte(uint64_t h, uint64_t object, uint64_t i, uint64_t width, uint64_t high)
{
    FFViveCBSSyntax *s = vvt(h);
    H266RawExtensionData *e = vvt_ext(object);
    int64_t value = s->gb ? 0 : e->data[i];
    if (!ffv_cbs_syntax_field(s, FFV_CBS_U, width, "reserved_payload_extension_data", NULL, 0, high, &value))
        return false;
    if (s->gb) e->data[i] = value;
    return true;
}
bool ff_vvt_marker(uint64_t h, uint64_t bit)
{
    int64_t value = bit;
    return ffv_cbs_syntax_field(vvt(h), FFV_CBS_U, 1,
           bit ? "vui_payload_bit_equal_to_one" : "vui_payload_bit_equal_to_zero", NULL, bit, bit, &value);
}
static inline FFViveCBSSyntax vvt_read_job(CodedBitstreamContext *ctx, GetBitContext *gb)
{ return (FFViveCBSSyntax){ .ctx = ctx, .gb = gb }; }
static inline FFViveCBSSyntax vvt_write_job(CodedBitstreamContext *ctx, PutBitContext *pb)
{ return (FFViveCBSSyntax){ .ctx = ctx, .pb = pb }; }
#define VVT_ENTRY(name, ...) do { \
    FFViveCBSSyntax j = _Generic((rw), GetBitContext *: vvt_read_job, PutBitContext *: vvt_write_job)(ctx, rw); \
    return vive_vvt_##name((uintptr_t)&j, __VA_ARGS__) ? 0 : (j.error < 0 ? j.error : AVERROR_BUG); \
} while (0)
#endif
