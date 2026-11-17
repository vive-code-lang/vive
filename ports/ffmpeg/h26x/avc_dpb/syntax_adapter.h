/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "syntax_api.h"

static H264SliceContext *vdpx_slice(uint64_t h) { return (H264SliceContext *)(uintptr_t)h; }
static GetBitContext *vdpx_bits(uint64_t h) { return (GetBitContext *)(uintptr_t)h; }

bool vdpx_bit(uint64_t h, uint64_t *v)
{
    *v = get_bits1(vdpx_bits(h));
    return true;
}
bool vdpx_skip_bit(uint64_t h)
{
    skip_bits1(vdpx_bits(h));
    return true;
}
bool vdpx_ue31(uint64_t h, uint64_t *v)
{
    *v = get_ue_golomb_31(vdpx_bits(h));
    return true;
}
bool vdpx_ue(uint64_t h, uint64_t *v)
{
    *v = get_ue_golomb_long(vdpx_bits(h));
    return true;
}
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
bool vdpx_mark_count(uint64_t h, uint64_t n)
{
    vdpx_slice(h)->nb_mmco = n;
    return true;
}
bool vdpx_report(uint64_t h, uint64_t kind, uint64_t op)
{
    static const char *const messages[] = {
        "reference count overflow\n", "illegal modification_of_pic_nums_idc %u\n",
        "illegal long ref in memory management control operation %d\n",
        "illegal memory management control operation %d\n",
    };
    av_log((void *)(uintptr_t)h, AV_LOG_ERROR, messages[kind], (unsigned)op);
    return true;
}

static int avc_decode_ref_pic_list_reordering(H264SliceContext *sl, void *logctx)
{
    return vive_avc_dpb_read_reordering((uintptr_t)&sl->gb, (uintptr_t)sl, (uintptr_t)logctx,
                                        sl->list_count, sl->ref_count[0], sl->ref_count[1])
           ? 0 : AVERROR_INVALIDDATA;
}

static int avc_decode_ref_pic_marking(H264SliceContext *sl, GetBitContext *gb,
                                      const H2645NAL *nal, void *logctx)
{
    return vive_avc_dpb_read_marking((uintptr_t)gb, (uintptr_t)sl, (uintptr_t)logctx,
                                     nal->type == H264_NAL_IDR_SLICE, FIELD_PICTURE(sl),
                                     sl->curr_pic_num, sl->max_pic_num, FF_ARRAY_ELEMS(sl->mmco))
           ? 0 : -1;
}
