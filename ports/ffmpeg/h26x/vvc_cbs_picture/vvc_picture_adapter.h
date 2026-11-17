/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_PICTURE_ADAPTER_H
#define VIVE_VVC_PICTURE_ADAPTER_H
#include <syntax_record.h>
#include <vive_vvc_cbs_picture.h>
#define VPH_MEMBER0(n,t,l) [VPH_##n] = FFV_CBS_MEMBER0(t,n,l),
#define VPH_MEMBER1(n,t,l) [VPH_##n] = FFV_CBS_MEMBER1(t,n,l),
#define VPH_MEMBER2(n,t,l) [VPH_##n] = FFV_CBS_MEMBER2(t,n,l),
static const FFViveCBSMember vph_members[] = {
#include <vvc_picture_members.inc>
};
#undef VPH_MEMBER0
#undef VPH_MEMBER1
#undef VPH_MEMBER2

static FFViveCBSSyntax *vph(uint64_t h) { return (FFViveCBSSyntax *)(uintptr_t)h; }
bool ff_vph_field(uint64_t h, uint64_t o, uint64_t tag, uint64_t i, uint64_t j, uint64_t code,
                  uint64_t width, uint64_t lo, uint64_t hi, uint64_t *out)
{
    const FFViveCBSMember *f = &vph_members[tag];
    uint8_t *cell = (uint8_t *)(uintptr_t)o + f->offset + i * f->stride[0] + j * f->stride[1];
    int subs[] = {f->stride[1] ? 2 : 1, i, j};
    return ffv_cbs_record_field(vph(h), f, cell, f->stride[0] ? subs : NULL, code, width, lo, hi, out);
}
static int cbs_h266_read_ref_pic_lists(CodedBitstreamContext *, GetBitContext *, const H266RawSPS *,
                                        const H266RawPPS *, H266RefPicLists *);
static int cbs_h266_write_ref_pic_lists(CodedBitstreamContext *, PutBitContext *, const H266RawSPS *,
                                         const H266RawPPS *, H266RefPicLists *);
static int cbs_h266_read_pred_weight_table(CodedBitstreamContext *, GetBitContext *, const H266RawSPS *,
                                           const H266RawPPS *, const H266RefPicLists *, uint8_t [2],
                                           H266RawPredWeightTable *);
static int cbs_h266_write_pred_weight_table(CodedBitstreamContext *, PutBitContext *, const H266RawSPS *,
                                            const H266RawPPS *, const H266RefPicLists *, uint8_t [2],
                                            H266RawPredWeightTable *);

bool ff_vph_parameter(uint64_t h, uint64_t bank, uint64_t id, uint64_t *out)
{
    FFViveCBSSyntax *s = vph(h);
    CodedBitstreamH266Context *vvc = s->ctx->priv_data;
    static const char *const names[] = {"VPS", "SPS", "PPS"};
    switch (bank) {
    case 2: *out = (uintptr_t)vvc->pps[id]; break;
    case 1: *out = (uintptr_t)vvc->sps[id]; break;
    default: *out = (uintptr_t)vvc->vps[id]; break;
    }
    if (!*out) {
        av_log(s->ctx->log_ctx, AV_LOG_ERROR, "%s id %d not available.\n", names[bank], (int)id);
        s->error = AVERROR_INVALIDDATA;
        return false;
    }
    return true;
}
bool ff_vph_ref_count(uint64_t ph, uint64_t i, uint64_t *count)
{
    *count = ((H266RawPictureHeader *)(uintptr_t)ph)->ph_ref_pic_lists.rpl_ref_list[i].num_ref_entries;
    return true;
}
bool ff_vph_refs(uint64_t h, uint64_t o, uint64_t seq, uint64_t pic)
{
    FFViveCBSSyntax *s = vph(h);
    H266RawPictureHeader *ph = (H266RawPictureHeader *)(uintptr_t)o;
    H266RawSPS *sps = (H266RawSPS *)(uintptr_t)seq;
    H266RawPPS *pps = (H266RawPPS *)(uintptr_t)pic;
    s->error = s->gb ? cbs_h266_read_ref_pic_lists(s->ctx, s->gb, sps, pps, &ph->ph_ref_pic_lists)
                     : cbs_h266_write_ref_pic_lists(s->ctx, s->pb, sps, pps, &ph->ph_ref_pic_lists);
    return s->error >= 0;
}
bool ff_vph_weights(uint64_t h, uint64_t o, uint64_t seq, uint64_t pic)
{
    FFViveCBSSyntax *s = vph(h);
    H266RawPictureHeader *ph = (H266RawPictureHeader *)(uintptr_t)o;
    H266RawSPS *sps = (H266RawSPS *)(uintptr_t)seq;
    H266RawPPS *pps = (H266RawPPS *)(uintptr_t)pic;
    uint8_t active[2] = {0};
    s->error = s->gb ? cbs_h266_read_pred_weight_table(s->ctx, s->gb, sps, pps,
                            &ph->ph_ref_pic_lists, active, &ph->ph_pred_weight_table)
                     : cbs_h266_write_pred_weight_table(s->ctx, s->pb, sps, pps,
                            &ph->ph_ref_pic_lists, active, &ph->ph_pred_weight_table);
    return s->error >= 0;
}
#endif
