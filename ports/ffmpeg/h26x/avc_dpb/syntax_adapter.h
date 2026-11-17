/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "syntax_api.h"
#include "bit_context.h"

static H264SliceContext *vdpx_slice(uint64_t h) { return (H264SliceContext *)(uintptr_t)h; }
bool vdpx_reorder_count(uint64_t h, uint64_t list, uint64_t n)
{
    vdpx_slice(h)->nb_ref_modifications[list] = n;
    return true;
}
bool vdpx_modification(uint64_t h, uint64_t list, uint64_t index, uint64_t op, uint64_t value)
{
    H264SliceContext *sl = vdpx_slice(h);
    sl->ref_modifications[list][index].val = value;
    sl->ref_modifications[list][index].op = op;
    return true;
}
bool vdpx_explicit(uint64_t h, uint64_t enabled)
{
    vdpx_slice(h)->explicit_ref_marking = enabled;
    return true;
}
bool vdpx_opcode(uint64_t h, uint64_t index, uint64_t op)
{
    vdpx_slice(h)->mmco[index].opcode = op;
    return true;
}
bool vdpx_short(uint64_t h, uint64_t index, uint64_t arg)
{
    vdpx_slice(h)->mmco[index].short_pic_num = arg;
    return true;
}
bool vdpx_long(uint64_t h, uint64_t index, uint64_t arg)
{
    vdpx_slice(h)->mmco[index].long_arg = arg;
    return true;
}
static int avc_decode_ref_pic_list_reordering(H264SliceContext *sl, void *logctx)
{
    FFViveH26xBits b = ff_vive_h26x_bits(&sl->gb);
    uint64_t next, error, detail;
    if (!vive_avc_dpb_read_reordering(b.data, b.bytes, (uintptr_t)sl, b.pos, b.limit,
                                      sl->list_count, sl->ref_count[0], sl->ref_count[1],
                                      &next, &error, &detail))
        return AVERROR_BUG;
    ff_vive_h26x_at(&sl->gb, next);
    if (error == 1)
        av_log(logctx, AV_LOG_ERROR, "reference count overflow\n");
    if (error == 2)
        av_log(logctx, AV_LOG_ERROR, "illegal modification_of_pic_nums_idc %u\n", (unsigned)detail);
    return error ? AVERROR_INVALIDDATA : 0;
}

static int avc_decode_ref_pic_marking(H264SliceContext *sl, GetBitContext *gb,
                                      const H2645NAL *nal, void *logctx)
{
    FFViveH26xBits b = ff_vive_h26x_bits(gb);
    uint64_t next, count, error, detail;
    if (!vive_avc_dpb_read_marking(b.data, b.bytes, (uintptr_t)sl, b.pos, b.limit,
                                   nal->type == H264_NAL_IDR_SLICE, FIELD_PICTURE(sl),
                                   sl->curr_pic_num, sl->max_pic_num, FF_ARRAY_ELEMS(sl->mmco),
                                   &next, &count, &error, &detail))
        return -1;
    ff_vive_h26x_at(gb, next);
    if (error == 1)
        av_log(logctx, AV_LOG_ERROR, "illegal long ref in memory management control operation %d\n",
               (int)detail);
    if (error == 2)
        av_log(logctx, AV_LOG_ERROR, "illegal memory management control operation %d\n", (int)detail);
    sl->nb_mmco = count;
    return error ? -1 : 0;
}
