/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FF_VIVE_AVC_SEI_SYNTAX_ADAPTER_H
#define FF_VIVE_AVC_SEI_SYNTAX_ADAPTER_H
#include <syntax_field.h>
#include <vive_avc_cbs_sei.h>

typedef struct AVCSEIJob {
    FFViveCBSSyntax io;
    const H264RawSPS *sps;
    const char *heading;
} AVCSEIJob;

static AVCSEIJob *avcsei_job(uint64_t handle) { return (AVCSEIJob *)(uintptr_t)handle; }

#define AVSEI_FIELD(name, type, expr, caption, subs) \
bool ff_avcsei_field_##name(uint64_t h, uint64_t object, uint64_t i, uint64_t j, uint64_t k, \
                            uint64_t encoding, uint64_t width, uint64_t low, uint64_t high, uint64_t *out) \
{ \
    FFViveCBSSyntax *s = &avcsei_job(h)->io; \
    type *p = (type *)(uintptr_t)object; \
    int64_t value = s->gb ? 0 : p->expr; \
    const int position[] = {subs, (int)i, (int)j, (int)k}; \
    if (!ffv_cbs_syntax_field(s, encoding, width, caption, subs ? position : NULL, low, high, &value)) \
        return false; \
    if (s->gb) \
        p->expr = value; \
    *out = p->expr; \
    return true; \
}
#include "avc_sei_members.inc"
#undef AVSEI_FIELD

bool ff_avcsei_heading(uint64_t h)
{
    AVCSEIJob *j = avcsei_job(h);
    ff_cbs_trace_header(j->io.ctx, j->heading);
    return true;
}

bool ff_avcsei_active(uint64_t h, uint64_t *present)
{
    AVCSEIJob *j = avcsei_job(h);
    j->sps = ((CodedBitstreamH264Context *)j->io.ctx->priv_data)->active_sps;
    *present = j->sps != NULL;
    return true;
}

bool ff_avcsei_select(uint64_t h, uint64_t id, uint64_t *present)
{
    AVCSEIJob *j = avcsei_job(h);
    j->sps = ((CodedBitstreamH264Context *)j->io.ctx->priv_data)->sps[id];
    *present = j->sps != NULL;
    return true;
}

bool ff_avcsei_present(uint64_t h, uint64_t id, uint64_t *present)
{
    CodedBitstreamH264Context *s = avcsei_job(h)->io.ctx->priv_data;
    *present = s->sps[id] != NULL;
    return true;
}

bool ff_avcsei_activate(uint64_t h)
{
    AVCSEIJob *j = avcsei_job(h);
    ((CodedBitstreamH264Context *)j->io.ctx->priv_data)->active_sps = j->sps;
    return true;
}

bool ff_avcsei_unavailable(uint64_t h, uint64_t error, uint64_t id)
{
    FFViveCBSSyntax *s = &avcsei_job(h)->io;
    if (error == 0)
        av_log(s->ctx->log_ctx, AV_LOG_ERROR, "SPS id %d not available.\n", (int)id);
    else
        av_log(s->ctx->log_ctx, AV_LOG_ERROR, "No active SPS for %s.\n",
               error == 1 ? "pic_timing" : "film_grain_characteristics");
    s->error = AVERROR_INVALIDDATA;
    return true;
}

bool ff_avcsei_presence(uint64_t h, uint64_t *nal, uint64_t *vcl, uint64_t *pic)
{
    const H264RawVUI *v = &avcsei_job(h)->sps->vui;
    *nal = v->nal_hrd_parameters_present_flag;
    *vcl = v->vcl_hrd_parameters_present_flag;
    *pic = v->pic_struct_present_flag;
    return true;
}

bool ff_avcsei_lengths(uint64_t h, uint64_t vcl, uint64_t *count, uint64_t *initial,
                      uint64_t *cpb, uint64_t *dpb, uint64_t *offset)
{
    const H264RawVUI *v = &avcsei_job(h)->sps->vui;
    const H264RawHRD *hrd = vcl ? &v->vcl_hrd_parameters : &v->nal_hrd_parameters;
    *count = hrd->cpb_cnt_minus1 + 1;
    *initial = hrd->initial_cpb_removal_delay_length_minus1 + 1;
    *cpb = hrd->cpb_removal_delay_length_minus1 + 1;
    *dpb = hrd->dpb_output_delay_length_minus1 + 1;
    *offset = hrd->time_offset_length;
    return true;
}

bool ff_avcsei_timestamp(uint64_t object, uint64_t index, uint64_t *stamp)
{
    H264RawSEIPicTiming *p = (H264RawSEIPicTiming *)(uintptr_t)object;
    *stamp = (uintptr_t)&p->timestamp[index];
    return true;
}

bool ff_avcsei_reserved(uint64_t h)
{
    int64_t value = 0;
    return ffv_cbs_syntax_field(&avcsei_job(h)->io, FFV_CBS_U, 8, "frame_packing_arrangement_reserved_byte",
                                NULL, 0, 0, &value);
}

bool ff_avcsei_colour(uint64_t h, uint64_t *luma, uint64_t *chroma, uint64_t *full,
                     uint64_t *primaries, uint64_t *transfer, uint64_t *matrix)
{
    const H264RawSPS *sps = avcsei_job(h)->sps;
    *luma = sps->bit_depth_luma_minus8;
    *chroma = sps->bit_depth_chroma_minus8;
    *full = sps->vui.video_full_range_flag;
    *primaries = sps->vui.colour_primaries;
    *transfer = sps->vui.transfer_characteristics;
    *matrix = sps->vui.matrix_coefficients;
    return true;
}

#define AVCSEI_MESSAGE(name, title) do { \
    AVCSEIJob j = { .io = FFV_CBS_CURSOR(ctx, rw), .heading = title }; \
    return vive_avsei_##name((uintptr_t)&j, (uintptr_t)current) ? 0 : j.io.error; \
} while (0)

#define AVCSEI_SPS_MESSAGE(name, title) do { \
    AVCSEIJob j = { .io = FFV_CBS_CURSOR(ctx, rw), .heading = title }; \
    return vive_avsei_##name((uintptr_t)&j, (uintptr_t)current, H264_MAX_SPS_COUNT) ? 0 : j.io.error; \
} while (0)
#endif
