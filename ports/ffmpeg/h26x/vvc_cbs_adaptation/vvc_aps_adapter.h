/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_APS_ADAPTER_H
#define VIVE_VVC_APS_ADAPTER_H
#include <syntax_record.h>
#include <vive_vvc_cbs_adaptation.h>
#define VVA_MEMBER0(n,t,l) [VVA_##n] = FFV_CBS_MEMBER0(t,n,l),
#define VVA_MEMBER1(n,t,l) [VVA_##n] = FFV_CBS_MEMBER1(t,n,l),
#define VVA_MEMBER2(n,t,l) [VVA_##n] = FFV_CBS_MEMBER2(t,n,l),
static const FFViveCBSMember vva_members[] = {
#include <vvc_aps_members.inc>
};
#undef VVA_MEMBER0
#undef VVA_MEMBER1
#undef VVA_MEMBER2

static int cbs_h266_read_nal_unit_header(CodedBitstreamContext *, GetBitContext *, H266RawNALUnitHeader *, int);
static int cbs_h266_write_nal_unit_header(CodedBitstreamContext *, PutBitContext *, H266RawNALUnitHeader *, int);
static int cbs_h266_read_extension_data(CodedBitstreamContext *, GetBitContext *, H266RawExtensionData *);
static int cbs_h266_write_extension_data(CodedBitstreamContext *, PutBitContext *, H266RawExtensionData *);
static int cbs_h266_read_rbsp_trailing_bits(CodedBitstreamContext *, GetBitContext *);
static int cbs_h266_write_rbsp_trailing_bits(CodedBitstreamContext *, PutBitContext *);

static FFViveCBSSyntax *vva(uint64_t h) { return (FFViveCBSSyntax *)(uintptr_t)h; }
bool ff_vva_field(uint64_t h, uint64_t o, uint64_t tag, uint64_t i, uint64_t j, uint64_t code,
                  uint64_t width, uint64_t lo, uint64_t hi, uint64_t *out)
{
    const FFViveCBSMember *f = &vva_members[tag];
    uint8_t *cell = (uint8_t *)(uintptr_t)o + f->offset + i * f->stride[0] + j * f->stride[1];
    int subs[] = {f->stride[1] ? 2 : 1, i, j};
    return ffv_cbs_record_field(vva(h), f, cell, f->stride[0] ? subs : NULL, code, width, lo, hi, out);
}
bool ff_vva_begin(uint64_t h, uint64_t o, uint64_t prefix)
{
    FFViveCBSSyntax *s = vva(h);
    H266RawNALUnitHeader *header = &((H266RawAPS *)(uintptr_t)o)->nal_unit_header;
    int kind = prefix ? VVC_PREFIX_APS_NUT : VVC_SUFFIX_APS_NUT;
    ff_cbs_trace_header(s->ctx, prefix ? "Prefix Adaptation parameter set" : "Suffix Adaptation parameter set");
    s->error = s->gb ? cbs_h266_read_nal_unit_header(s->ctx, s->gb, header, kind)
                     : cbs_h266_write_nal_unit_header(s->ctx, s->pb, header, kind);
    return s->error >= 0;
}
bool ff_vva_extra(uint64_t h, uint64_t o)
{
    FFViveCBSSyntax *s = vva(h);
    H266RawExtensionData *ext = &((H266RawAPS *)(uintptr_t)o)->extension_data;
    s->error = s->gb ? cbs_h266_read_extension_data(s->ctx, s->gb, ext)
                     : cbs_h266_write_extension_data(s->ctx, s->pb, ext);
    return s->error >= 0;
}
bool ff_vva_end(uint64_t h)
{
    FFViveCBSSyntax *s = vva(h);
    s->error = s->gb ? cbs_h266_read_rbsp_trailing_bits(s->ctx, s->gb)
                     : cbs_h266_write_rbsp_trailing_bits(s->ctx, s->pb);
    return s->error >= 0;
}
bool ff_vva_invalid(uint64_t h) { vva(h)->error = AVERROR_INVALIDDATA; return true; }
#endif
