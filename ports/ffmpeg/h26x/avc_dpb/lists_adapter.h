/* SPDX-License-Identifier: LGPL-2.1-or-later
 * H.264 picture projections. Copyright (c) 2003 Michael Niedermayer.
 */
#include "lists_api.h"

static H264Context *vdpl_context(uint64_t h) { return (H264Context *)(uintptr_t)h; }
static H264SliceContext *vdpl_slice(uint64_t h) { return (H264SliceContext *)(uintptr_t)h; }
static H264Picture *vdpl_pic(uint64_t p) { return (H264Picture *)(uintptr_t)p; }
static H264Ref *vdpl_ref(uint64_t r) { return (H264Ref *)(uintptr_t)r; }

bool vdpl_picture(uint64_t h, uint64_t is_long, uint64_t slot, uint64_t *out)
{
    H264Context *ctx = vdpl_context(h);
    *out = (uintptr_t)(is_long ? ctx->long_ref[slot] : ctx->short_ref[slot]);
    return true;
}

bool vdpl_properties(uint64_t p, uint64_t *mask, uint64_t *number, uint64_t *poc)
{
    const H264Picture *pic = vdpl_pic(p);
    *mask = (uint32_t)pic->reference;
    *number = (uint32_t)pic->frame_num;
    *poc = (uint32_t)pic->poc;
    return true;
}

bool vdpl_field_poc(uint64_t p, uint64_t bottom, uint64_t *out)
{
    *out = (uint32_t)vdpl_pic(p)->field_poc[bottom];
    return true;
}

bool vdpl_frame_stride(uint64_t p, uint64_t plane, uint64_t *out)
{
    *out = (uint32_t)vdpl_pic(p)->f->linesize[plane];
    return true;
}

bool vdpl_shape(uint64_t p, uint64_t *width, uint64_t *height, uint64_t *fmt)
{
    const AVFrame *f = vdpl_pic(p)->f;
    *width = (uint32_t)f->width;
    *height = (uint32_t)f->height;
    *fmt = (uint32_t)f->format;
    return true;
}

bool vdpl_storage(uint64_t p, uint64_t *out)
{
    *out = (uintptr_t)vdpl_pic(p)->f->buf[0]->buffer;
    return true;
}

bool vdpl_number(uint64_t p, uint64_t id)
{
    vdpl_pic(p)->pic_id = (int32_t)id;
    return true;
}

bool vdpl_entry(uint64_t sl, uint64_t list, uint64_t index, uint64_t *out)
{
    *out = (uintptr_t)&vdpl_slice(sl)->ref_list[list][index];
    return true;
}

bool vdpl_default(uint64_t h, uint64_t list, uint64_t *out)
{
    *out = (uintptr_t)&vdpl_context(h)->default_ref[list];
    return true;
}

bool vdpl_parent(uint64_t r, uint64_t *out)
{
    *out = (uintptr_t)vdpl_ref(r)->parent;
    return true;
}

static void ref_from_h264pic(H264Ref *dst, const H264Picture *src)
{
    memcpy(dst->data, src->f->data, sizeof(dst->data));
    memcpy(dst->linesize, src->f->linesize, sizeof(dst->linesize));
    dst->reference = src->reference;
    dst->poc = src->poc;
    dst->pic_id = src->pic_id;
    dst->parent = src;
}

bool vdpl_project(uint64_t r, uint64_t p)
{
    ref_from_h264pic(vdpl_ref(r), vdpl_pic(p));
    return true;
}

bool vdpl_copy(uint64_t dst, uint64_t src)
{
    *vdpl_ref(dst) = *vdpl_ref(src);
    return true;
}

bool vdpl_swap(uint64_t a, uint64_t b)
{
    FFSWAP(H264Ref, *vdpl_ref(a), *vdpl_ref(b));
    return true;
}

bool vdpl_zero(uint64_t r, uint64_t count)
{
    memset(vdpl_ref(r), 0, sizeof(H264Ref) * count);
    return true;
}

bool vdpl_stride(uint64_t r, uint64_t plane, uint64_t *out)
{
    *out = (uint32_t)vdpl_ref(r)->linesize[plane];
    return true;
}

bool vdpl_plane(uint64_t r, uint64_t plane, uint64_t delta, uint64_t stride)
{
    H264Ref *ref = vdpl_ref(r);
    if (delta)
        ref->data[plane] += (int32_t)delta;
    ref->linesize[plane] = (int32_t)stride;
    return true;
}

bool vdpl_field(uint64_t r, uint64_t parity, uint64_t poc)
{
    H264Ref *ref = vdpl_ref(r);
    ref->reference = parity;
    ref->poc = (int32_t)poc;
    return true;
}

bool vdpl_ref_id(uint64_t r, uint64_t id)
{
    vdpl_ref(r)->pic_id = (int32_t)id;
    return true;
}

bool vdpl_discard(uint64_t h)
{
    av_log(vdpl_context(h)->avctx, AV_LOG_ERROR, "Discarding mismatching reference\n");
    return true;
}

bool vdpl_trace(uint64_t h, uint64_t r, uint64_t list)
{
#ifdef TRACE
    H264Ref *ref = vdpl_ref(r);
    ff_tlog(vdpl_context(h)->avctx, "List%d: %s fn:%d 0x%p\n", (int)list,
            ref->parent ? (ref->parent->long_ref ? "LT" : "ST") : "??",
            ref->pic_id, ref->data[0]);
#endif
    return true;
}

static void pic_as_field(H264Ref *pic, const int parity)
{
    av_assert0(vive_avc_dpb_field((uintptr_t)pic, parity));
}

static int mismatches_ref(const H264Context *h, const H264Picture *pic)
{
    uint64_t mismatch;
    av_assert0(vive_avc_dpb_mismatch((uintptr_t)h->cur_pic_ptr, (uintptr_t)pic, &mismatch));
    return mismatch != 0;
}

static void h264_initialise_ref_list(H264Context *h, H264SliceContext *sl)
{
    uint8_t order[32];
#ifdef TRACE
    const unsigned trace = 1;
#else
    const unsigned trace = 0;
#endif
    av_assert0(vive_avc_dpb_initial_lists((uintptr_t)h, (uintptr_t)sl, order, sizeof(order),
        (uintptr_t)h->cur_pic_ptr, h->short_ref_count, h->picture_structure, FIELD_PICTURE(h),
        sl->slice_type_nos == AV_PICTURE_TYPE_B, sl->list_count, sl->ref_count[0],
        sl->ref_count[1], trace));
}

static void h264_fill_mbaff_ref_list(H264SliceContext *sl)
{
    av_assert0(vive_avc_dpb_mbaff_lists((uintptr_t)sl, sl->list_count, sl->ref_count[0],
                                       sl->ref_count[1]));
}
