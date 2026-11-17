/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_VPS_ADAPTER_H
#define VIVE_VVC_VPS_ADAPTER_H
#include <syntax_record.h>
#include <vive_vvc_cbs_vps.h>
#define VVP_MEMBER0(n,t,l) [VVP_##n] = FFV_CBS_MEMBER0(t,n,l),
#define VVP_MEMBER1(n,t,l) [VVP_##n] = FFV_CBS_MEMBER1(t,n,l),
#define VVP_MEMBER2(n,t,l) [VVP_##n] = FFV_CBS_MEMBER2(t,n,l),
static const FFViveCBSMember vvp_members[] = {
#include <vvc_vps_members.inc>
};
#undef VVP_MEMBER0
#undef VVP_MEMBER1
#undef VVP_MEMBER2

static int cbs_h266_read_nal_unit_header(CodedBitstreamContext *, GetBitContext *, H266RawNALUnitHeader *, int);
static int cbs_h266_write_nal_unit_header(CodedBitstreamContext *, PutBitContext *, H266RawNALUnitHeader *, int);
static int cbs_h266_read_extension_data(CodedBitstreamContext *, GetBitContext *, H266RawExtensionData *);
static int cbs_h266_write_extension_data(CodedBitstreamContext *, PutBitContext *, H266RawExtensionData *);
static int cbs_h266_read_rbsp_trailing_bits(CodedBitstreamContext *, GetBitContext *);
static int cbs_h266_write_rbsp_trailing_bits(CodedBitstreamContext *, PutBitContext *);

static FFViveCBSSyntax *vvp(uint64_t h) { return (FFViveCBSSyntax *)(uintptr_t)h; }
bool ff_vvp_field(uint64_t h, uint64_t o, uint64_t tag, uint64_t i, uint64_t j, uint64_t code,
                  uint64_t width, uint64_t lo, uint64_t hi, uint64_t *out)
{
    const FFViveCBSMember *f = &vvp_members[tag];
    uint8_t *cell = (uint8_t *)(uintptr_t)o + f->offset + i * f->stride[0] + j * f->stride[1];
    int subs[] = {f->stride[1] ? 2 : 1, i, j};
    return ffv_cbs_record_field(vvp(h), f, cell, f->stride[0] ? subs : NULL, code, width, lo, hi, out);
}
static int cbs_h266_read_profile_tier_level(CodedBitstreamContext *, GetBitContext *, H266RawProfileTierLevel *, int, int);
static int cbs_h266_write_profile_tier_level(CodedBitstreamContext *, PutBitContext *, H266RawProfileTierLevel *, int, int);
static int cbs_h266_read_dpb_parameters(CodedBitstreamContext *, GetBitContext *, H266DpbParameters *, uint8_t, uint8_t);
static int cbs_h266_write_dpb_parameters(CodedBitstreamContext *, PutBitContext *, H266DpbParameters *, uint8_t, uint8_t);
static int cbs_h266_read_general_timing_hrd_parameters(CodedBitstreamContext *, GetBitContext *, H266RawGeneralTimingHrdParameters *);
static int cbs_h266_write_general_timing_hrd_parameters(CodedBitstreamContext *, PutBitContext *, H266RawGeneralTimingHrdParameters *);
static int cbs_h266_read_ols_timing_hrd_parameters(CodedBitstreamContext *, GetBitContext *, H266RawOlsTimingHrdParameters *, uint8_t, uint8_t, const H266RawGeneralTimingHrdParameters *);
static int cbs_h266_write_ols_timing_hrd_parameters(CodedBitstreamContext *, PutBitContext *, H266RawOlsTimingHrdParameters *, uint8_t, uint8_t, const H266RawGeneralTimingHrdParameters *);
static H266RawVPS *vvp_set(uint64_t o) { return (H266RawVPS *)(uintptr_t)o; }

#define VVP_CHILD(s, name, ...) do { \
    (s)->error = (s)->gb ? cbs_h266_read_##name((s)->ctx, (s)->gb, __VA_ARGS__) \
                         : cbs_h266_write_##name((s)->ctx, (s)->pb, __VA_ARGS__); \
    return (s)->error >= 0; \
} while (0)

bool ff_vvp_begin(uint64_t h, uint64_t object)
{
    FFViveCBSSyntax *io = vvp(h);
    ff_cbs_trace_header(io->ctx, "Video Parameter Set");
    VVP_CHILD(io, nal_unit_header, &vvp_set(object)->nal_unit_header, VVC_VPS_NUT);
}
bool ff_vvp_layer_order(uint64_t h, uint64_t i, uint64_t now, uint64_t previous)
{
    av_log(vvp(h)->ctx->log_ctx, AV_LOG_ERROR, "vps_layer_id[%d](%d) should > vps_layer_id[%d](%d).\n",
           (int)i, (int)now, (int)i - 1, (int)previous);
    vvp(h)->error = AVERROR_INVALIDDATA;
    return true;
}
bool ff_vvp_ols_mode(uint64_t h)
{
    av_log(vvp(h)->ctx->log_ctx, AV_LOG_ERROR, "ols_mode_idc == 3, patch welcome");
    return true;
}
bool ff_vvp_invalid(uint64_t h) { vvp(h)->error = AVERROR_INVALIDDATA; return true; }
bool ff_vvp_position(uint64_t h, uint64_t *at)
{
    FFViveCBSSyntax *s = vvp(h);
    *at = s->gb ? get_bits_count(s->gb) : put_bits_count(s->pb);
    return true;
}
bool ff_vvp_alignment(uint64_t h)
{
    int64_t zero = 0;
    return ffv_cbs_syntax_field(vvp(h), FFV_CBS_U, 1, "vps_ptl_alignment_zero_bit", NULL, 0, 0, &zero);
}
bool ff_vvp_profile(uint64_t h, uint64_t o, uint64_t i, uint64_t present, uint64_t tid)
{
    FFViveCBSSyntax *io = vvp(h);
    VVP_CHILD(io, profile_tier_level, &vvp_set(o)->vps_profile_tier_level[i], present, tid);
}
bool ff_vvp_dpb(uint64_t h, uint64_t o, uint64_t i, uint64_t tid, uint64_t all)
{
    FFViveCBSSyntax *io = vvp(h);
    VVP_CHILD(io, dpb_parameters, &vvp_set(o)->vps_dpb_params[i], tid, all);
}
bool ff_vvp_general(uint64_t h, uint64_t o)
{
    FFViveCBSSyntax *io = vvp(h);
    VVP_CHILD(io, general_timing_hrd_parameters, &vvp_set(o)->vps_general_timing_hrd_parameters);
}
bool ff_vvp_reserve_timing(uint64_t h, uint64_t o, uint64_t additional)
{
    FFViveCBSSyntax *io = vvp(h);
    if (io->gb) {
        io->error = cbs_h266_alloc_extra_timing(vvp_set(o), additional);
        return io->error >= 0;
    }
    return true;
}
bool ff_vvp_timing(uint64_t h, uint64_t o, uint64_t i, uint64_t first, uint64_t last)
{
    FFViveCBSSyntax *io = vvp(h);
    H266RawVPS *vps = vvp_set(o);
    VVP_CHILD(io, ols_timing_hrd_parameters, cbs_h266_vps_timing(vps, i), first, last,
              &vps->vps_general_timing_hrd_parameters);
}
bool ff_vvp_extra(uint64_t h, uint64_t o)
{
    FFViveCBSSyntax *io = vvp(h);
    VVP_CHILD(io, extension_data, &vvp_set(o)->extension_data);
}
bool ff_vvp_end(uint64_t h)
{
    FFViveCBSSyntax *io = vvp(h);
    io->error = io->gb ? cbs_h266_read_rbsp_trailing_bits(io->ctx, io->gb)
                       : cbs_h266_write_rbsp_trailing_bits(io->ctx, io->pb);
    return io->error >= 0;
}
#undef VVP_CHILD
#endif
