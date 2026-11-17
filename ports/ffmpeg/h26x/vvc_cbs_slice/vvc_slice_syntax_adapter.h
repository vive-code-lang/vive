/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_vvc_cbs_slice.h>
#include <syntax_record.h>

typedef struct VVSHJob {
    FFViveCBSSyntax io;
    H266RawSliceHeader *sh;
    const H266RawPictureHeader *ph;
    const H266RawPPS *pps;
    const H266RawSPS *sps;
    const H266RefPicLists *lists;
} VVSHJob;

enum VVSHOwner { VVSH_SH, VVSH_PH, VVSH_PPS, VVSH_SPS };
static const struct { enum VVSHOwner owner; FFViveCBSMember member; } vvsh_fields[] = {
#define VVSH_FIELD(name, owner, type, rank, label) [VVSH_##name] = { VVSH_##owner, FFV_CBS_MEMBER##rank(type, name, label) },
#include <vvc_slice_members.inc>
#undef VVSH_FIELD
};

bool ff_vvsh_field(uint64_t h, uint64_t tag, uint64_t i, uint64_t encoding, uint64_t width,
                   uint64_t low, uint64_t high, uint64_t *out)
{
    VVSHJob *j = (void *)(uintptr_t)h;
    const void *owners[] = { [VVSH_SH] = j->sh, [VVSH_PH] = j->ph, [VVSH_PPS] = j->pps, [VVSH_SPS] = j->sps };
    const FFViveCBSMember *f = &vvsh_fields[tag].member;
    uint8_t *slot = (uint8_t *)owners[vvsh_fields[tag].owner] + f->offset + i * f->stride[0];
    return ffv_cbs_record_field(&j->io, f, slot, f->stride[0] ? (int[]){ 1, i } : NULL,
                                encoding, width, low, high, out);
}

/* The same enclosing FFmpeg bit cursor enters each nested syntax production. */
#define VVSH_CALLEES(dir, cursor) \
static int cbs_h266_##dir##_nal_unit_header(CodedBitstreamContext *, cursor *, H266RawNALUnitHeader *, int); \
static int cbs_h266_##dir##_picture_header(CodedBitstreamContext *, cursor *, H266RawPictureHeader *); \
static int cbs_h266_##dir##_ref_pic_lists(CodedBitstreamContext *, cursor *, const H266RawSPS *, const H266RawPPS *, H266RefPicLists *); \
static int cbs_h266_##dir##_pred_weight_table(CodedBitstreamContext *, cursor *, const H266RawSPS *, const H266RawPPS *, const H266RefPicLists *, uint8_t [2], H266RawPredWeightTable *); \
static int cbs_h266_##dir##_byte_alignment(CodedBitstreamContext *, cursor *);
VVSH_CALLEES(read, GetBitContext)
VVSH_CALLEES(write, PutBitContext)
#undef VVSH_CALLEES

#define VVSH_CALL(j, name, ...) \
    (((j)->io.error = (j)->io.gb ? cbs_h266_read_##name((j)->io.ctx, (j)->io.gb, ##__VA_ARGS__) \
                                 : cbs_h266_write_##name((j)->io.ctx, (j)->io.pb, ##__VA_ARGS__)) >= 0)

bool ff_vvsh_begin(uint64_t h, uint64_t *nal)
{
    VVSHJob *j = (void *)(uintptr_t)h;
    ff_cbs_trace_header(j->io.ctx, "Slice Header");
    if (!VVSH_CALL(j, nal_unit_header, &j->sh->nal_unit_header, -1))
        return false;
    *nal = j->sh->nal_unit_header.nal_unit_type;
    return true;
}

bool ff_vvsh_picture(uint64_t h, uint64_t embedded, uint64_t *present)
{
    VVSHJob *j = (void *)(uintptr_t)h;
    CodedBitstreamH266Context *h266 = j->io.ctx->priv_data;
    if (embedded) {
        if (!VVSH_CALL(j, picture_header, &j->sh->sh_picture_header))
            return false;
        j->ph = &j->sh->sh_picture_header;
    } else {
        j->ph = h266->ph;
    }
    *present = !!j->ph;
    return true;
}

bool ff_vvsh_lookup(uint64_t h, uint64_t which, uint64_t *id, uint64_t *present)
{
    VVSHJob *j = (void *)(uintptr_t)h;
    CodedBitstreamH266Context *h266 = j->io.ctx->priv_data;
    if (which == 1) {
        *id = j->ph->ph_pic_parameter_set_id;
        j->pps = h266->pps[*id];
        *present = !!j->pps;
    } else {
        *id = j->pps->pps_seq_parameter_set_id;
        j->sps = h266->sps[*id];
        *present = !!j->sps;
    }
    return true;
}

bool ff_vvsh_lists(uint64_t h, uint64_t local)
{
    VVSHJob *j = (void *)(uintptr_t)h;
    if (local) {
        j->lists = &j->sh->sh_ref_pic_lists;
        return VVSH_CALL(j, ref_pic_lists, j->sps, j->pps, &j->sh->sh_ref_pic_lists);
    }
    j->lists = &j->ph->ph_ref_pic_lists;
    return true;
}

bool ff_vvsh_entries(uint64_t h, uint64_t side, uint64_t *out)
{
    *out = ((VVSHJob *)(uintptr_t)h)->lists->rpl_ref_list[side].num_ref_entries;
    return true;
}

bool ff_vvsh_weights(uint64_t h)
{
    VVSHJob *j = (void *)(uintptr_t)h;
    return VVSH_CALL(j, pred_weight_table, j->sps, j->pps, j->lists, j->sh->num_ref_idx_active,
                     &j->sh->sh_pred_weight_table);
}

bool ff_vvsh_align(uint64_t h)
{
    VVSHJob *j = (void *)(uintptr_t)h;
    return VVSH_CALL(j, byte_alignment);
}
#undef VVSH_CALL

bool ff_vvsh_error(uint64_t h, uint64_t kind, uint64_t n)
{
    VVSHJob *j = (void *)(uintptr_t)h;
    void *log = j->io.ctx->log_ctx;
    switch (kind) {
    case 0: av_log(log, AV_LOG_ERROR, "Picture header not available.\n"); break;
    case 1: av_log(log, AV_LOG_ERROR, "PPS id %d not available.\n", (int)n); break;
    case 2: av_log(log, AV_LOG_ERROR, "SPS id %d not available.\n", (int)n); break;
    case 3: av_log(log, AV_LOG_ERROR, "invalid CurrSubpicIdx %d\n", (int)n); break;
    case 4: av_log(log, AV_LOG_ERROR, "Inter slice but no reference pictures available for RPL%d.\n", (int)n); break;
    case 5: case 6: {
        const char *ch = kind == 5 ? "cb" : "cr";
        av_log(log, AV_LOG_ERROR, "pps_%s_qp_offset + sh_%s_qp_offset (%d) not in range [-12, 12].\n", ch, ch, (int)n);
        break;
    }
    case 7: av_log(log, AV_LOG_ERROR, "pps_joint_cbcr_qp_offset_value + sh_joint_cbcr_qp_offset (%d)not in range [-12, 12]. \n", (int)n); break;
    default: av_log(log, AV_LOG_ERROR, "Too many entry points: %"PRIu32".\n", (uint32_t)n); break;
    }
    j->io.error = kind == 9 ? AVERROR_PATCHWELCOME : AVERROR_INVALIDDATA;
    return true;
}
