/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_vvc_cbs_references.h>
#include <syntax_record.h>

#define VVR_FIELD(symbol, rank, type, name, label) [VVR_##symbol] = FFV_CBS_MEMBER##rank(type, name, label),
static const FFViveCBSMember vvr_fields[] = {
#include <vvc_ref_members.inc>
};
#undef VVR_FIELD

bool ff_vvr_field(uint64_t h, uint64_t o, uint64_t tag, uint64_t i, uint64_t j, uint64_t encoding,
                  uint64_t width, uint64_t lo, uint64_t hi, uint64_t *out)
{
    FFViveCBSSyntax *io = (void *)(uintptr_t)h;
    const FFViveCBSMember *f = &vvr_fields[tag];
    uint8_t *cell = (uint8_t *)(uintptr_t)o + f->offset + i * f->stride[0] + j * f->stride[1];
    int subs[] = { f->stride[1] ? 2 : 1, i, j };
    return ffv_cbs_record_field(io, f, cell, f->stride[0] ? subs : NULL, encoding, width, lo, hi, out);
}

bool ff_vvr_sequence(uint64_t h, uint64_t side, uint64_t *id, uint64_t *layer, uint64_t *presets,
                     uint64_t *long_term, uint64_t *inter, uint64_t *weighted, uint64_t *bipred, uint64_t *poc)
{
    const H266RawSPS *s = (const void *)(uintptr_t)h;
    *id = s->sps_video_parameter_set_id;
    *layer = s->nal_unit_header.nuh_layer_id;
    *presets = s->sps_num_ref_pic_lists[side];
    *long_term = s->sps_long_term_ref_pics_flag;
    *inter = s->sps_inter_layer_prediction_enabled_flag;
    *weighted = s->sps_weighted_pred_flag;
    *bipred = s->sps_weighted_bipred_flag;
    *poc = s->sps_log2_max_pic_order_cnt_lsb_minus4;
    return true;
}

bool ff_vvr_video(uint64_t h, uint64_t id, uint64_t *vps, uint64_t *layers)
{
    FFViveCBSSyntax *io = (void *)(uintptr_t)h;
    CodedBitstreamH266Context *c = io->ctx->priv_data;
    const H266RawVPS *v = c->vps[id];
    *vps = (uintptr_t)v;
    *layers = v ? v->vps_max_layers_minus1 + 1 : 0;
    return true;
}

bool ff_vvr_layer_id(uint64_t h, uint64_t i, uint64_t *id)
{
    *id = ((const H266RawVPS *)(uintptr_t)h)->vps_layer_id[i];
    return true;
}

bool ff_vvr_direct(uint64_t h, uint64_t i, uint64_t j, uint64_t *flag)
{
    *flag = ((const H266RawVPS *)(uintptr_t)h)->vps_direct_ref_layer_flag[i][j];
    return true;
}

bool ff_vvr_report(uint64_t h, uint64_t kind, uint64_t n)
{
    FFViveCBSSyntax *io = (void *)(uintptr_t)h;
    switch (kind) {
    case 0: av_log(io->ctx->log_ctx, AV_LOG_ERROR, "VPS id %d not available.\n", (int)n); break;
    case 1: av_log(io->ctx->log_ctx, AV_LOG_ERROR, "vps_layer_id %d not available.\n", (int)n); break;
    case 2: av_log(io->ctx->log_ctx, AV_LOG_ERROR, "num_direct_ref_layers needs > 0.\n"); break;
    default: av_log(io->ctx->log_ctx, AV_LOG_ERROR, "can't infer the rpl_idx[i]\n"); break;
    }
    io->error = kind == 3 ? AVERROR_PATCHWELCOME : AVERROR_INVALIDDATA;
    return true;
}

bool ff_vvr_list(uint64_t h, uint64_t side, uint64_t *out)
{
    *out = (uintptr_t)&((H266RefPicLists *)(uintptr_t)h)->rpl_ref_list[side];
    return true;
}

bool ff_vvr_copy(uint64_t h, uint64_t seq, uint64_t side, uint64_t index)
{
    H266RefPicListStruct *list = (void *)(uintptr_t)h;
    const H266RawSPS *sps = (const void *)(uintptr_t)seq;
    *list = sps->sps_ref_pic_list_struct[side][index];
    return true;
}
