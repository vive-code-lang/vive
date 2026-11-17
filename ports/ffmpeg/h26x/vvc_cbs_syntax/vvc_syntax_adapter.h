/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_SYNTAX_ADAPTER_H
#define VIVE_VVC_SYNTAX_ADAPTER_H
#include <syntax_field.h>
#include <syntax_member.h>
#include <vive_vvc_cbs_syntax.h>

typedef struct VVCSyntax {
    FFViveCBSSyntax io;
    GetBitContext start;
} VVCSyntax;

static int cbs_h266_read_picture_header(CodedBitstreamContext *, GetBitContext *, H266RawPictureHeader *);
static int cbs_h266_write_picture_header(CodedBitstreamContext *, PutBitContext *, H266RawPictureHeader *);

#define VVS_MEMBER(name, type, label) [VVS_##name] = FFV_CBS_MEMBER0(type, name, label),
#define VVS_ARRAY(name, type, label) [VVS_##name] = FFV_CBS_MEMBER1(type, name, label),
static const FFViveCBSMember vvs_members[] = {
#include <vvc_syntax_members.inc>
};
#undef VVS_MEMBER
#undef VVS_ARRAY

static VVCSyntax *vvs(uint64_t h) { return (VVCSyntax *)(uintptr_t)h; }

bool ff_vvcsyn_field(uint64_t h, uint64_t object, uint64_t tag, uint64_t i, uint64_t encoding,
                     uint64_t width, uint64_t lo, uint64_t hi, uint64_t *out)
{
    const FFViveCBSMember *f = &vvs_members[tag];
    void *ptr = (uint8_t *)(uintptr_t)object + f->offset + i * f->stride[0];
    int subs[] = {1, i};
    FFViveCBSSyntax *io = &vvs(h)->io;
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

bool ff_vvcsyn_literal(uint64_t h, uint64_t tag, uint64_t width, uint64_t lo,
                       uint64_t hi, uint64_t input, uint64_t *out)
{
    static const char *const names[] = { "forbidden_zero_bit", "rbsp_stop_one_bit",
        "rbsp_alignment_zero_bit", "byte_alignment_bit_equal_to_one",
        "byte_alignment_bit_equal_to_zero", "gci_alignment_zero_bit", "extension_data" };
    int64_t value = input;
    if (!ffv_cbs_syntax_field(&vvs(h)->io, FFV_CBS_U, width, names[tag], NULL, lo, hi, &value))
        return false;
    *out = value;
    return true;
}

bool ff_vvcsyn_cursor(uint64_t h, uint64_t *position)
{
    FFViveCBSSyntax *s = &vvs(h)->io;
    *position = s->gb ? get_bits_count(s->gb) : put_bits_count(s->pb);
    return true;
}
bool ff_vvcsyn_heading(uint64_t h, uint64_t kind)
{
    static const char *const names[] = {
        [VVC_OPI_NUT] = "Operating point information", [VVC_DCI_NUT] = "Decoding capability information",
        [VVC_AUD_NUT] = "Access Unit Delimiter", [VVC_PH_NUT] = "Picture Header",
        [VVC_PREFIX_SEI_NUT] = "Prefix Supplemental Enhancement Information",
        [VVC_SUFFIX_SEI_NUT] = "Suffix Supplemental Enhancement Information",
    };
    ff_cbs_trace_header(vvs(h)->io.ctx, names[kind]);
    return true;
}
bool ff_vvcsyn_gci(uint64_t object, uint64_t *address)
{
    *address = (uintptr_t)&((H266RawProfileTierLevel *)(uintptr_t)object)->general_constraints_info;
    return true;
}
bool ff_vvcsyn_profile(uint64_t object, uint64_t index, uint64_t *address)
{
    *address = (uintptr_t)&((H266RawDCI *)(uintptr_t)object)->dci_profile_tier_level[index];
    return true;
}
bool ff_vvcsyn_extension(uint64_t object, uint64_t kind, uint64_t *address)
{
    *address = kind == VVC_OPI_NUT ? (uintptr_t)&((H266RawOPI *)(uintptr_t)object)->extension_data
                                   : (uintptr_t)&((H266RawDCI *)(uintptr_t)object)->extension_data;
    return true;
}
bool ff_vvcsyn_picture(uint64_t h, uint64_t object)
{
    FFViveCBSSyntax *s = &vvs(h)->io;
    H266RawPictureHeader *ph = &((H266RawPH *)(uintptr_t)object)->ph_picture_header;
    s->error = s->gb ? cbs_h266_read_picture_header(s->ctx, s->gb, ph)
                     : cbs_h266_write_picture_header(s->ctx, s->pb, ph);
    return s->error >= 0;
}
bool ff_vvcsyn_messages(uint64_t h, uint64_t object, uint64_t prefix)
{
    FFViveCBSSyntax *s = &vvs(h)->io;
    SEIRawMessageList *list = &((H266RawSEI *)(uintptr_t)object)->message_list;
    s->error = s->gb ? ff_cbs_sei_read_message_list(s->ctx, s->gb, list, prefix)
                     : ff_cbs_sei_write_message_list(s->ctx, s->pb, list, prefix);
    return s->error >= 0;
}
bool ff_vvcsyn_bit_count(uint64_t h, uint64_t object, uint64_t *count, uint64_t *reading)
{
    VVCSyntax *j = vvs(h);
    if (j->io.gb) j->start = *j->io.gb;
    *reading = j->io.gb != NULL;
    *count = *reading ? 0 : ((H266RawExtensionData *)(uintptr_t)object)->bit_length;
    return true;
}
bool ff_vvcsyn_more(uint64_t h, uint64_t *more)
{
    *more = ff_cbs_h2645_read_more_rbsp_data(vvs(h)->io.gb);
    return true;
}
bool ff_vvcsyn_skip(uint64_t h) { skip_bits(vvs(h)->io.gb, 1); return true; }
bool ff_vvcsyn_set_length(uint64_t obj, uint64_t count)
{
    ((H266RawExtensionData *)(uintptr_t)obj)->bit_length = count;
    return true;
}
bool ff_vvcsyn_restore(uint64_t h) { *vvs(h)->io.gb = vvs(h)->start; return true; }
bool ff_vvcsyn_allocate(uint64_t h, uint64_t object, uint64_t count)
{
    H266RawExtensionData *ext = (H266RawExtensionData *)(uintptr_t)object;
    ext->data_ref = av_buffer_allocz(count + AV_INPUT_BUFFER_PADDING_SIZE);
    if (!ext->data_ref) { vvs(h)->io.error = AVERROR(ENOMEM); return false; }
    ext->data = ext->data_ref->data;
    return true;
}
bool ff_vvcsyn_byte(uint64_t object, uint64_t index, uint64_t *value)
{
    *value = ((H266RawExtensionData *)(uintptr_t)object)->data[index];
    return true;
}
bool ff_vvcsyn_merge_byte(uint64_t object, uint64_t index, uint64_t value)
{
    ((H266RawExtensionData *)(uintptr_t)object)->data[index] |= value;
    return true;
}
#endif
