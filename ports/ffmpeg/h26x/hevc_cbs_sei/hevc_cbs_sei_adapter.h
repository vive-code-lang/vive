/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FF_HEVC_CBS_SEI_ADAPTER_H
#define FF_HEVC_CBS_SEI_ADAPTER_H
#include <vive_hevc_cbs_sei.h>

typedef struct HSEIJob {
    CodedBitstreamContext *ctx;
    CodedBitstreamH265Context *h265;
    const H265RawSPS *sps;
    GetBitContext *gb;
    PutBitContext *pb;
    SEIMessageState *state;
    void *current;
    int start, error;
} HSEIJob;

static HSEIJob *hsei_job(uint64_t h) { return (HSEIJob *)(uintptr_t)h; }

enum HSEIWire { HS_PLAIN, HS_UNSIGNED, HS_SIGNED, HS_UE, HS_SE, HS_INFER, HS_STORED };

static bool hsei_field(HSEIJob *j, int op, int width, uint32_t min, uint32_t max,
                       const char *name, const int *subs, int64_t *field)
{
    int err = 0;
    uint32_t uval = *field;
    int32_t sval = *field;
    if (op == HS_STORED)
        return true;
    if (op == HS_INFER) {
        if (j->gb)
            *field = min;
        else if (*field != min) {
            av_log(j->ctx->log_ctx, AV_LOG_ERROR, "%s does not match inferred value: "
                   "%"PRId64", but should be %"PRId64".\n", name, *field, (int64_t)min);
            j->error = AVERROR_INVALIDDATA;
            return false;
        }
        return true;
    }
    switch (op) {
    case HS_PLAIN:
        err = j->gb ? ff_cbs_read_simple_unsigned(j->ctx, j->gb, width, name, &uval)
                    : ff_cbs_write_simple_unsigned(j->ctx, j->pb, width, name, uval);
        break;
    case HS_UNSIGNED:
        err = j->gb ? ff_cbs_read_unsigned(j->ctx, j->gb, width, name, subs, &uval, min, max)
                    : ff_cbs_write_unsigned(j->ctx, j->pb, width, name, subs, uval, min, max);
        break;
    case HS_SIGNED:
        err = j->gb ? ff_cbs_read_signed(j->ctx, j->gb, width, name, subs, &sval, min, max)
                    : ff_cbs_write_signed(j->ctx, j->pb, width, name, subs, sval, min, max);
        break;
    case HS_UE:
        err = j->gb ? ff_cbs_read_ue_golomb(j->ctx, j->gb, name, subs, &uval, min, max)
                    : ff_cbs_write_ue_golomb(j->ctx, j->pb, name, subs, uval, min, max);
        break;
    case HS_SE:
        err = j->gb ? ff_cbs_read_se_golomb(j->ctx, j->gb, name, subs, &sval, min, max)
                    : ff_cbs_write_se_golomb(j->ctx, j->pb, name, subs, sval, min, max);
        break;
    }
    if (err < 0) {
        j->error = err;
        return false;
    }
    *field = op == HS_SIGNED || op == HS_SE ? (int64_t)sval : (int64_t)uval;
    return true;
}

/* The original spelling, including the subscript variables, is observable
 * through the application's CBS trace callback. Each accessor also preserves
 * the signedness and size of its member in the FFmpeg ABI. */
#define HS_MEMBER(type, member, spelling, access, dimensions) \
    bool ff_hsei_field_##member(uint64_t h, uint64_t indices, uint64_t coding, uint64_t width, \
                                uint64_t min, uint64_t max, uint64_t *out) \
    { \
        HSEIJob *j = hsei_job(h); \
        type *object = j->current; \
        int subs[] = { dimensions, indices & 0xffff, (indices >> 16) & 0xffff, (indices >> 32) & 0xffff }; \
        int64_t v = j->gb && coding != HS_STORED ? 0 : object->access; \
        if (!hsei_field(j, coding, width, min, max, spelling, dimensions ? subs : NULL, &v)) \
            return false; \
        if (j->gb && coding != HS_STORED) \
            object->access = v; \
        *out = object->access; \
        return true; \
    }
#define HS0(type, f) HS_MEMBER(type, f, #f, f, 0)
#define HS1(type, f, a) HS_MEMBER(type, f, #f "[" #a "]", f[subs[1]], 1)
#define HS2(type, f, a, b) HS_MEMBER(type, f, #f "[" #a "][" #b "]", f[subs[1]][subs[2]], 2)
#define HS3(type, f, a, b, c) HS_MEMBER(type, f, #f "[" #a "][" #b "][" #c "]", f[subs[1]][subs[2]][subs[3]], 3)
#include <hevc_cbs_sei_members.inc>
#undef HS0
#undef HS1
#undef HS2
#undef HS3
#undef HS_MEMBER

bool ff_hsei_active_sps(uint64_t h, uint64_t *found)
{
    *found = hsei_job(h)->sps != NULL;
    return true;
}

bool ff_hsei_select_sps(uint64_t h, uint64_t id, uint64_t *found)
{
    HSEIJob *j = hsei_job(h);
    j->sps = j->h265->sps[id];
    *found = j->sps != NULL;
    if (j->sps)
        j->h265->active_sps = j->sps;
    return true;
}

bool ff_hsei_select_vps(uint64_t h, uint64_t id, uint64_t *found, uint64_t *first, uint64_t *last)
{
    HSEIJob *j = hsei_job(h);
    const H265RawVPS *vps = j->h265->vps[id];
    *found = vps != NULL;
    *first = vps ? vps->vps_base_layer_internal_flag : 0;
    *last = vps ? vps->vps_max_layers_minus1 : 0;
    if (vps)
        j->h265->active_vps = vps;
    return true;
}

bool ff_hsei_reference_sps(uint64_t h, uint64_t id)
{
    HSEIJob *j = hsei_job(h);
    j->h265->active_sps = j->h265->sps[id];
    return true;
}

bool ff_hsei_hrd_flags(uint64_t h, uint64_t *vui, uint64_t *hrd, uint64_t *nal,
                       uint64_t *vcl, uint64_t *sub)
{
    const H265RawSPS *sps = hsei_job(h)->sps;
    const H265RawHRDParameters *r = &sps->vui.hrd_parameters;
    *vui = sps->vui_parameters_present_flag;
    *hrd = sps->vui.vui_hrd_parameters_present_flag;
    *nal = r->nal_hrd_parameters_present_flag;
    *vcl = r->vcl_hrd_parameters_present_flag;
    *sub = r->sub_pic_hrd_params_present_flag;
    return true;
}

bool ff_hsei_hrd_lengths(uint64_t h, uint64_t *initial, uint64_t *removal, uint64_t *output,
                         uint64_t *du, uint64_t *increment)
{
    const H265RawHRDParameters *r = &hsei_job(h)->sps->vui.hrd_parameters;
    *initial = 1 + r->initial_cpb_removal_delay_length_minus1;
    *removal = 1 + r->au_cpb_removal_delay_length_minus1;
    *output = 1 + r->dpb_output_delay_length_minus1;
    *du = 1 + r->dpb_output_delay_du_length_minus1;
    *increment = 1 + r->du_cpb_removal_delay_increment_length_minus1;
    return true;
}

bool ff_hsei_hrd_detail(uint64_t h, uint64_t *count, uint64_t *timing)
{
    const H265RawHRDParameters *r = &hsei_job(h)->sps->vui.hrd_parameters;
    *count = r->cpb_cnt_minus1[0];
    *timing = r->sub_pic_cpb_params_in_pic_timing_sei_flag;
    return true;
}

bool ff_hsei_scan_flags(uint64_t h, uint64_t *fields, uint64_t *interlaced, uint64_t *progressive)
{
    const H265RawSPS *s = hsei_job(h)->sps;
    *fields = s->vui.frame_field_info_present_flag;
    *interlaced = s->profile_tier_level.general_interlaced_source_flag;
    *progressive = s->profile_tier_level.general_progressive_source_flag;
    return true;
}

bool ff_hsei_colour(uint64_t h, uint64_t *luma, uint64_t *chroma, uint64_t *full, uint64_t *primary,
                    uint64_t *transfer, uint64_t *matrix)
{
    const H265RawSPS *s = hsei_job(h)->sps;
    *luma = s->bit_depth_luma_minus8;
    *chroma = s->bit_depth_chroma_minus8;
    *full = s->vui.video_full_range_flag;
    *primary = s->vui.colour_primaries;
    *transfer = s->vui.transfer_characteristics;
    *matrix = s->vui.matrix_coefficients;
    return true;
}

bool ff_hsei_chroma(uint64_t h, uint64_t *out)
{
    *out = hsei_job(h)->sps->chroma_format_idc;
    return true;
}

bool ff_hsei_extension(uint64_t h, uint64_t writing, uint64_t *present)
{
    HSEIJob *j = hsei_job(h);
    *present = writing ? j->state->extension_present :
        ff_cbs_h2645_payload_extension_present(j->gb, j->state->payload_size,
                                               get_bits_count(j->gb) - j->start);
    return true;
}

bool ff_hsei_mark_extension(uint64_t h)
{
    hsei_job(h)->state->extension_present = 1;
    return true;
}

bool ff_hsei_error(uint64_t h, uint64_t reason, uint64_t id)
{
    HSEIJob *j = hsei_job(h);
    const char *const errors[] = {
        "SPS id %d not available.\n",
        "Buffering period SEI requires HRD parameters to be present in SPS.\n",
        "Buffering period SEI requires NAL or VCL HRD parameters to be present.\n",
        "No active SPS for pic_timing.\n",
        "No active SPS for film_grain_characteristics.\n",
        "VPS id %d not available for active parameter sets.\n",
        "No active SPS for decoded picture hash.\n",
        "refDispWidthBits > 32 is not supported\n",
        "refViewDistBits > 32 is not supported\n"
    };
    av_log(j->ctx->log_ctx, AV_LOG_ERROR, errors[reason], (int)id);
    j->error = reason >= 7 ? AVERROR_PATCHWELCOME : AVERROR_INVALIDDATA;
    return false;
}
#endif
