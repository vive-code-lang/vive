/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_SPS_ADAPTER_H
#define VIVE_VVC_SPS_ADAPTER_H
#include <syntax_record.h>
#include <vive_vvc_cbs_sps.h>

#define VSQ_MEMBER0(n,t,m,l) [VSQ_##n] = FFV_CBS_MEMBER0(t,m,l),
#define VSQ_MEMBER1(n,t,m,l) [VSQ_##n] = FFV_CBS_MEMBER1(t,m,l),
#define VSQ_MEMBER2(n,t,m,l) [VSQ_##n] = FFV_CBS_MEMBER2(t,m,l),
static const FFViveCBSMember vsq_members[] = {
#include <vvc_sps_members.inc>
};
#undef VSQ_MEMBER0
#undef VSQ_MEMBER1
#undef VSQ_MEMBER2

static FFViveCBSSyntax *vsq_job(uint64_t h) { return (FFViveCBSSyntax *)(uintptr_t)h; }
bool ff_vsq_field(uint64_t h, uint64_t object, uint64_t tag, uint64_t i, uint64_t j,
                  uint64_t encoding, uint64_t width, uint64_t low, uint64_t high, uint64_t *value)
{
    const FFViveCBSMember *field = &vsq_members[tag];
    uint8_t *p = (uint8_t *)(uintptr_t)object + field->offset + i * field->stride[0] + j * field->stride[1];
    int subs[] = {field->stride[1] ? 2 : 1, i, j};
    return ffv_cbs_record_field(vsq_job(h), field, p, field->stride[0] ? subs : NULL,
                                encoding, width, low, high, value);
}

bool ff_vsq_heading(uint64_t job) { ff_cbs_trace_header(vsq_job(job)->ctx, "Sequence Parameter Set"); return true; }
bool ff_vsq_invalid(uint64_t job) { vsq_job(job)->error = AVERROR_INVALIDDATA; return true; }
bool ff_vsq_lookup_vps(uint64_t job, uint64_t id, uint64_t *object)
{
    CodedBitstreamH266Context *priv = vsq_job(job)->ctx->priv_data;
    *object = (uintptr_t)priv->vps[id];
    return true;
}
bool ff_vsq_allocate_vps(uint64_t job, uint64_t *object)
{
    *object = (uintptr_t)av_refstruct_allocz(sizeof(H266RawVPS));
    if (!*object) vsq_job(job)->error = AVERROR(ENOMEM);
    return *object != 0;
}
bool ff_vsq_install_vps(uint64_t job, uint64_t object)
{
    CodedBitstreamH266Context *priv = vsq_job(job)->ctx->priv_data;
    priv->vps[0] = (H266RawVPS *)(uintptr_t)object;
    return true;
}
bool ff_vsq_alignment(uint64_t job, uint64_t *bit)
{
    FFViveCBSSyntax *io = vsq_job(job);
    *bit = (io->gb ? get_bits_count(io->gb) : put_bits_count(io->pb)) & 7;
    return true;
}
bool ff_vsq_alignment_zero(uint64_t job)
{
    int64_t zero = 0;
    return ffv_cbs_syntax_field(vsq_job(job), FFV_CBS_U, 1, "sps_vui_alignment_zero_bit", NULL, 0, 0, &zero);
}
bool ff_vsq_copy_rpl(uint64_t object, uint64_t index)
{
    H266RawSPS *s = (H266RawSPS *)(uintptr_t)object;
    s->sps_ref_pic_list_struct[1][index] = s->sps_ref_pic_list_struct[0][index];
    return true;
}
bool ff_vsq_report_subpic_id(uint64_t job, uint64_t size)
{
    av_log(vsq_job(job)->ctx->log_ctx, AV_LOG_ERROR, "sps_subpic_id_len_minus1(%d) is too small\n", (int)size);
    return true;
}
static int cbs_h266_read_nal_unit_header(CodedBitstreamContext *, GetBitContext *, H266RawNALUnitHeader *, int);
static int cbs_h266_read_profile_tier_level(CodedBitstreamContext *, GetBitContext *, H266RawProfileTierLevel *, int, int);
static int cbs_h266_read_dpb_parameters(CodedBitstreamContext *, GetBitContext *, H266DpbParameters *, uint8_t, uint8_t);
static int cbs_h266_read_ref_pic_list_struct(CodedBitstreamContext *, GetBitContext *, H266RefPicListStruct *, uint8_t, uint8_t, const H266RawSPS *);
static int cbs_h266_read_general_timing_hrd_parameters(CodedBitstreamContext *, GetBitContext *, H266RawGeneralTimingHrdParameters *);
static int cbs_h266_read_ols_timing_hrd_parameters(CodedBitstreamContext *, GetBitContext *, H266RawOlsTimingHrdParameters *, uint8_t, uint8_t, const H266RawGeneralTimingHrdParameters *);
static int cbs_h266_read_vui_payload(CodedBitstreamContext *, GetBitContext *, H266RawVUI *, uint16_t, uint8_t);
static int cbs_h266_read_vui_parameters_default(CodedBitstreamContext *, GetBitContext *, H266RawVUI *);
static int cbs_h266_read_sps_range_extension(CodedBitstreamContext *, GetBitContext *, H266RawSPS *);
static int cbs_h266_read_extension_data(CodedBitstreamContext *, GetBitContext *, H266RawExtensionData *);
static int cbs_h266_read_rbsp_trailing_bits(CodedBitstreamContext *, GetBitContext *);
static int cbs_h266_write_nal_unit_header(CodedBitstreamContext *, PutBitContext *, H266RawNALUnitHeader *, int);
static int cbs_h266_write_profile_tier_level(CodedBitstreamContext *, PutBitContext *, H266RawProfileTierLevel *, int, int);
static int cbs_h266_write_dpb_parameters(CodedBitstreamContext *, PutBitContext *, H266DpbParameters *, uint8_t, uint8_t);
static int cbs_h266_write_ref_pic_list_struct(CodedBitstreamContext *, PutBitContext *, H266RefPicListStruct *, uint8_t, uint8_t, const H266RawSPS *);
static int cbs_h266_write_general_timing_hrd_parameters(CodedBitstreamContext *, PutBitContext *, H266RawGeneralTimingHrdParameters *);
static int cbs_h266_write_ols_timing_hrd_parameters(CodedBitstreamContext *, PutBitContext *, H266RawOlsTimingHrdParameters *, uint8_t, uint8_t, const H266RawGeneralTimingHrdParameters *);
static int cbs_h266_write_vui_payload(CodedBitstreamContext *, PutBitContext *, H266RawVUI *, uint16_t, uint8_t);
static int cbs_h266_write_vui_parameters_default(CodedBitstreamContext *, PutBitContext *, H266RawVUI *);
static int cbs_h266_write_sps_range_extension(CodedBitstreamContext *, PutBitContext *, H266RawSPS *);
static int cbs_h266_write_extension_data(CodedBitstreamContext *, PutBitContext *, H266RawExtensionData *);
static int cbs_h266_write_rbsp_trailing_bits(CodedBitstreamContext *, PutBitContext *);
#define VSQ_CHILD(name, ...) do { \
    io->error = io->gb ? cbs_h266_read_##name(io->ctx, io->gb, __VA_ARGS__) \
                       : cbs_h266_write_##name(io->ctx, io->pb, __VA_ARGS__); \
    return io->error >= 0; \
} while (0)
bool ff_vsq_syntax_nal_unit_header(uint64_t job, uint64_t object, uint64_t expected)
{
    FFViveCBSSyntax *io = vsq_job(job);
    H266RawSPS *s = (H266RawSPS *)(uintptr_t)object;
    VSQ_CHILD(nal_unit_header, &s->nal_unit_header, expected);
}
bool ff_vsq_syntax_profile_tier_level(uint64_t job, uint64_t object, uint64_t present, uint64_t last)
{
    FFViveCBSSyntax *io = vsq_job(job);
    H266RawSPS *s = (H266RawSPS *)(uintptr_t)object;
    VSQ_CHILD(profile_tier_level, &s->profile_tier_level, present, last);
}
bool ff_vsq_syntax_dpb_parameters(uint64_t job, uint64_t object, uint64_t last, uint64_t all)
{
    FFViveCBSSyntax *io = vsq_job(job);
    H266RawSPS *s = (H266RawSPS *)(uintptr_t)object;
    VSQ_CHILD(dpb_parameters, &s->sps_dpb_params, last, all);
}
bool ff_vsq_syntax_ref_pic_list_struct(uint64_t job, uint64_t object, uint64_t list, uint64_t index)
{
    FFViveCBSSyntax *io = vsq_job(job);
    H266RawSPS *s = (H266RawSPS *)(uintptr_t)object;
    VSQ_CHILD(ref_pic_list_struct, &s->sps_ref_pic_list_struct[list][index], list, index, s);
}
bool ff_vsq_syntax_general_timing_hrd_parameters(uint64_t job, uint64_t object)
{
    FFViveCBSSyntax *io = vsq_job(job);
    H266RawSPS *s = (H266RawSPS *)(uintptr_t)object;
    VSQ_CHILD(general_timing_hrd_parameters, &s->sps_general_timing_hrd_parameters);
}
bool ff_vsq_syntax_ols_timing_hrd_parameters(uint64_t job, uint64_t object, uint64_t first, uint64_t last)
{
    FFViveCBSSyntax *io = vsq_job(job);
    H266RawSPS *s = (H266RawSPS *)(uintptr_t)object;
    VSQ_CHILD(ols_timing_hrd_parameters, &s->sps_ols_timing_hrd_parameters, first, last, &s->sps_general_timing_hrd_parameters);
}
bool ff_vsq_syntax_vui_payload(uint64_t job, uint64_t object, uint64_t bytes, uint64_t chroma)
{
    FFViveCBSSyntax *io = vsq_job(job);
    H266RawSPS *s = (H266RawSPS *)(uintptr_t)object;
    VSQ_CHILD(vui_payload, &s->vui, bytes, chroma);
}
bool ff_vsq_syntax_vui_parameters_default(uint64_t job, uint64_t object)
{
    FFViveCBSSyntax *io = vsq_job(job);
    H266RawSPS *s = (H266RawSPS *)(uintptr_t)object;
    VSQ_CHILD(vui_parameters_default, &s->vui);
}
bool ff_vsq_syntax_sps_range_extension(uint64_t job, uint64_t object)
{
    FFViveCBSSyntax *io = vsq_job(job);
    H266RawSPS *s = (H266RawSPS *)(uintptr_t)object;
    VSQ_CHILD(sps_range_extension, s);
}
bool ff_vsq_syntax_extension_data(uint64_t job, uint64_t object)
{
    FFViveCBSSyntax *io = vsq_job(job);
    H266RawSPS *s = (H266RawSPS *)(uintptr_t)object;
    VSQ_CHILD(extension_data, &s->extension_data);
}
bool ff_vsq_syntax_rbsp_trailing_bits(uint64_t job, uint64_t object)
{
    FFViveCBSSyntax *io = vsq_job(job);
    io->error = io->gb ? cbs_h266_read_rbsp_trailing_bits(io->ctx, io->gb) : cbs_h266_write_rbsp_trailing_bits(io->ctx, io->pb);
    return io->error >= 0;
}
#undef VSQ_CHILD
#endif
