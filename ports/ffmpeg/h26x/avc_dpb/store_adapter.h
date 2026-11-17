/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "store_api.h"

static H264Context *vdps_context(uint64_t h) { return (H264Context *)(uintptr_t)h; }
static H264Picture *vdps_picture(uint64_t p) { return (H264Picture *)(uintptr_t)p; }

bool vdps_short_count(uint64_t h, uint64_t *n) { *n = vdps_context(h)->short_ref_count; return true; }
bool vdps_short_at(uint64_t h, uint64_t i, uint64_t *p)
{
    *p = (uintptr_t)vdps_context(h)->short_ref[i];
    return true;
}
bool vdps_long_at(uint64_t h, uint64_t i, uint64_t *p)
{
    *p = (uintptr_t)vdps_context(h)->long_ref[i];
    return true;
}
bool vdps_delayed_at(uint64_t h, uint64_t i, uint64_t *p)
{
    *p = (uintptr_t)vdps_context(h)->delayed_pic[i];
    return true;
}
bool vdps_short_put(uint64_t h, uint64_t i, uint64_t p)
{
    vdps_context(h)->short_ref[i] = vdps_picture(p);
    return true;
}
bool vdps_set_count(uint64_t h, uint64_t n) { vdps_context(h)->short_ref_count = n; return true; }
bool vdps_forget_long(uint64_t owner, uint64_t i, uint64_t pic)
{
    H264Context *h = vdps_context(owner);
    vdps_picture(pic)->long_ref = 0;
    h->long_ref[i] = NULL;
    h->long_ref_count--;
    return true;
}
bool vdps_frame_num(uint64_t p, uint64_t *n) { *n = (uint32_t)vdps_picture(p)->frame_num; return true; }
bool vdps_ref_mask(uint64_t p, uint64_t *mask) { *mask = vdps_picture(p)->reference; return true; }
bool vdps_set_mask(uint64_t p, uint64_t mask) { vdps_picture(p)->reference = mask; return true; }
bool vdps_ec_present(uint64_t h) { return vdps_context(h)->last_pic_for_ec.f->data[0] != NULL; }
bool vdps_retain_ec(uint64_t owner, uint64_t pic)
{
    H264Picture *last = &vdps_context(owner)->last_pic_for_ec;
    ff_h264_unref_picture(last);
    ff_h264_ref_picture(last, vdps_picture(pic));
    return true;
}
bool vdps_reset_defaults(uint64_t owner)
{
    H264Context *h = vdps_context(owner);
    memset(h->default_ref, 0, sizeof(h->default_ref));
    return true;
}
bool vdps_trace_label(uint64_t h, uint64_t is_long)
{
    av_log(vdps_context(h)->avctx, AV_LOG_DEBUG, "%s term list:\n", is_long ? "long" : "short");
    return true;
}
bool vdps_trace_picture(uint64_t owner, uint64_t i, uint64_t raw)
{
    H264Picture *pic = vdps_picture(raw);
    av_log(vdps_context(owner)->avctx, AV_LOG_DEBUG, "%"PRIu32" fn:%d poc:%d %p\n",
           (uint32_t)i, pic->frame_num, pic->poc, pic->f->data[0]);
    return true;
}
bool vdps_trace_match(uint64_t owner, uint64_t i, uint64_t raw)
{
    H264Picture *pic = vdps_picture(raw);
    av_log(vdps_context(owner)->avctx, AV_LOG_DEBUG, "%d %d %p\n", (int)i, pic->frame_num, pic);
    return true;
}
bool vdps_trace_remove(uint64_t h, uint64_t frame, uint64_t count)
{
    av_log(vdps_context(h)->avctx, AV_LOG_DEBUG, "remove short %d count %d\n", (int)frame, (int)count);
    return true;
}

static void print_short_term(const H264Context *h)
{
    vive_avc_dpb_print((uintptr_t)h, 0, h->avctx->debug & FF_DEBUG_MMCO, h->short_ref_count);
}
static void print_long_term(const H264Context *h)
{
    vive_avc_dpb_print((uintptr_t)h, 1, h->avctx->debug & FF_DEBUG_MMCO, 16);
}
static int pic_num_extract(const H264Context *h, int encoded, int *parity)
{
    uint64_t id, structure;
    vive_avc_pic_num((uint32_t)encoded, h->picture_structure, FIELD_PICTURE(h), &id, &structure);
    *parity = structure;
    return (int32_t)(uint32_t)id;
}
static H264Picture *find_short(H264Context *h, int number, int *where)
{
    uint64_t pic, index;
    vive_avc_dpb_find((uintptr_t)h, (uint32_t)number, h->avctx->debug & FF_DEBUG_MMCO, &pic, &index);
    if (pic)
        *where = index;
    return vdps_picture(pic);
}
static void remove_short_at_index(H264Context *h, int index)
{
    vive_avc_dpb_remove_at((uintptr_t)h, index);
}
static H264Picture *remove_short(H264Context *h, int frame, int mask)
{
    uint64_t pic;
    vive_avc_dpb_remove_short((uintptr_t)h, (uint32_t)frame, (uint32_t)mask,
                              h->avctx->debug & FF_DEBUG_MMCO, &pic);
    return vdps_picture(pic);
}
static H264Picture *remove_long(H264Context *h, int index, int mask)
{
    uint64_t pic;
    vive_avc_dpb_remove_long((uintptr_t)h, index, (uint32_t)mask, &pic);
    return vdps_picture(pic);
}
void ff_h264_remove_all_refs(H264Context *h) { vive_avc_dpb_clear((uintptr_t)h); }
