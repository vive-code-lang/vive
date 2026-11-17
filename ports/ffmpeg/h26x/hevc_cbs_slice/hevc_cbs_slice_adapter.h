/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FF_HEVC_CBS_SLICE_ADAPTER_H
#define FF_HEVC_CBS_SLICE_ADAPTER_H
#include <vive_hevc_cbs_slice.h>

/* The upstream source instantiates its syntax template first for GetBitContext
 * and then for PutBitContext. Other syntax providers can own these callees. */
static int cbs_h265_write_nal_unit_header(CodedBitstreamContext *, PutBitContext *, H265RawNALUnitHeader *, int);
static int cbs_h265_write_st_ref_pic_set(CodedBitstreamContext *, PutBitContext *, H265RawSTRefPicSet *, int, const H265RawSPS *);
static int cbs_h265_write_byte_alignment(CodedBitstreamContext *, PutBitContext *);

typedef struct CSLSlice {
    CodedBitstreamContext *ctx;
    H265RawSliceHeader *slice;
    const H265RawPPS *pps;
    const H265RawSPS *sps;
    const H265RawSTRefPicSet *rps;
    GetBitContext *gb;
    PutBitContext *pb;
    int error;
} CSLSlice;

static CSLSlice *csl_job(uint64_t h) { return (CSLSlice *)(uintptr_t)h; }

static bool csl_ok(CSLSlice *j, int status)
{
    if (status >= 0)
        return true;
    j->error = status;
    return false;
}

enum CSLField { CSL_PLAIN, CSL_UNSIGNED, CSL_SIGNED, CSL_UE, CSL_SE, CSL_INFER, CSL_STORED };

static bool csl_field(CSLSlice *j, enum CSLField coding, int width, int64_t low, int64_t high,
                      const char *name, const int *subs, int64_t *value)
{
    uint32_t u = *value;
    int32_t s = *value;
    int err;
    switch (coding) {
    case CSL_STORED:
        return true;
    case CSL_INFER:
        if (j->gb)
            *value = low;
        else if (*value != low) {
            av_log(j->ctx->log_ctx, AV_LOG_ERROR, "%s does not match inferred value: "
                   "%"PRId64", but should be %"PRId64".\n", name, *value, low);
            return csl_ok(j, AVERROR_INVALIDDATA);
        }
        return true;
    case CSL_PLAIN:
        err = j->gb ? ff_cbs_read_simple_unsigned(j->ctx, j->gb, width, name, &u)
                    : ff_cbs_write_simple_unsigned(j->ctx, j->pb, width, name, u);
        break;
    case CSL_UNSIGNED:
        err = j->gb ? ff_cbs_read_unsigned(j->ctx, j->gb, width, name, subs, &u, low, high)
                    : ff_cbs_write_unsigned(j->ctx, j->pb, width, name, subs, u, low, high);
        break;
    case CSL_UE:
        err = j->gb ? ff_cbs_read_ue_golomb(j->ctx, j->gb, name, subs, &u, low, high)
                    : ff_cbs_write_ue_golomb(j->ctx, j->pb, name, subs, u, low, high);
        break;
    case CSL_SE:
        err = j->gb ? ff_cbs_read_se_golomb(j->ctx, j->gb, name, subs, &s, low, high)
                    : ff_cbs_write_se_golomb(j->ctx, j->pb, name, subs, s, low, high);
        break;
    default:
        av_unreachable("invalid HEVC slice field coding");
    }
    *value = coding == CSL_SE ? (int64_t)s : (int64_t)u;
    return csl_ok(j, err);
}

#define CSL_MEMBER(member, access, rank, name) \
    bool ff_csl_field_##member(uint64_t h, uint64_t sub, uint64_t coding, uint64_t width, \
                               uint64_t low, uint64_t high, uint64_t *out) \
    { \
        CSLSlice *j = csl_job(h); \
        const unsigned i = sub & 0xffff, k = (sub >> 16) & 0xffff; \
        const int subs[] = { rank, i, k }; \
        int64_t v = j->gb && coding != CSL_STORED ? 0 : j->slice->access; \
        if (!csl_field(j, coding, width, low, high, name, rank ? subs : NULL, &v)) \
            return false; \
        if (j->gb && coding != CSL_STORED) j->slice->access = v; \
        *out = (int64_t)j->slice->access; \
        return true; \
    }
#define CSL0(member) CSL_MEMBER(member, member, 0, #member)
#define CSL1(member) CSL_MEMBER(member, member[i], 1, #member "[i]")
#define CSL2(member) CSL_MEMBER(member, member[i][k], 2, #member "[i][j]")
#define CSL_PARAM(owner, member) \
    bool ff_csl_param_##member(uint64_t h, uint64_t *out) { *out = (int64_t)csl_job(h)->owner->member; return true; }
#include <hevc_cbs_slice_members.inc>
#undef CSL0
#undef CSL1
#undef CSL2
#undef CSL_PARAM
#undef CSL_MEMBER

bool ff_csl_nal(uint64_t h, uint64_t *kind)
{
    CSLSlice *j = csl_job(h);
    H265RawNALUnitHeader *nal = &j->slice->nal_unit_header;
    ff_cbs_trace_header(j->ctx, "Slice Segment Header");
    int err = j->gb ? cbs_h265_read_nal_unit_header(j->ctx, j->gb, nal, -1)
                    : cbs_h265_write_nal_unit_header(j->ctx, j->pb, nal, -1);
    *kind = nal->nal_unit_type;
    return csl_ok(j, err);
}

bool ff_csl_pps(uint64_t h, uint64_t id, uint64_t *sps)
{
    CSLSlice *j = csl_job(h);
    CodedBitstreamH265Context *c = j->ctx->priv_data;
    j->pps = c->pps[id];
    if (!j->pps) {
        av_log(j->ctx->log_ctx, AV_LOG_ERROR, "PPS id %d not available.\n", (int)id);
        return false;
    }
    c->active_pps = j->pps;
    *sps = j->pps->pps_seq_parameter_set_id;
    return true;
}

bool ff_csl_sps(uint64_t h, uint64_t id)
{
    CSLSlice *j = csl_job(h);
    CodedBitstreamH265Context *c = j->ctx->priv_data;
    j->sps = c->sps[id];
    if (!j->sps) {
        av_log(j->ctx->log_ctx, AV_LOG_ERROR, "SPS id %d not available.\n", (int)id);
        return false;
    }
    c->active_sps = j->sps;
    return true;
}

bool ff_csl_embedded(uint64_t h, uint64_t count)
{
    CSLSlice *j = csl_job(h);
    H265RawSTRefPicSet *rps = &j->slice->short_term_ref_pic_set;
    int err = j->gb ? cbs_h265_read_st_ref_pic_set(j->ctx, j->gb, rps, count, j->sps)
                    : cbs_h265_write_st_ref_pic_set(j->ctx, j->pb, rps, count, j->sps);
    j->rps = rps;
    return csl_ok(j, err);
}

bool ff_csl_rps(uint64_t h, uint64_t i)
{
    CSLSlice *j = csl_job(h);
    j->rps = &j->sps->st_ref_pic_set[i];
    return true;
}

bool ff_csl_counts(uint64_t h, uint64_t *negative, uint64_t *positive)
{
    const H265RawSTRefPicSet *r = csl_job(h)->rps;
    *negative = r->num_negative_pics;
    *positive = r->num_positive_pics;
    return true;
}

bool ff_csl_negative(uint64_t h, uint64_t i, uint64_t *v) { *v = csl_job(h)->rps->used_by_curr_pic_s0_flag[i]; return true; }
bool ff_csl_positive(uint64_t h, uint64_t i, uint64_t *v) { *v = csl_job(h)->rps->used_by_curr_pic_s1_flag[i]; return true; }
bool ff_csl_long(uint64_t h, uint64_t i, uint64_t *v) { *v = csl_job(h)->sps->used_by_curr_pic_lt_sps_flag[i]; return true; }

bool ff_csl_no_slot(uint64_t h)
{
    av_log(csl_job(h)->ctx->log_ctx, AV_LOG_ERROR, "Invalid stream: short-term ref pic set contains too many pictures "
           "to use with current picture reference enabled.\n");
    return false;
}

bool ff_csl_excess(uint64_t h, uint64_t count)
{
    CSLSlice *j = csl_job(h);
    av_log(j->ctx->log_ctx, AV_LOG_ERROR, "Too many entry points: %"PRIu16".\n", (uint16_t)count);
    return csl_ok(j, AVERROR_PATCHWELCOME);
}

bool ff_csl_align(uint64_t h)
{
    CSLSlice *j = csl_job(h);
    return csl_ok(j, j->gb ? cbs_h265_read_byte_alignment(j->ctx, j->gb)
                           : cbs_h265_write_byte_alignment(j->ctx, j->pb));
}
#endif
