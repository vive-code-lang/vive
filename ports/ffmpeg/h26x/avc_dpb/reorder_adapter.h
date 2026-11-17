/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "reorder_api.h"

static H264SliceContext *vdpr_slice(uint64_t s) { return (H264SliceContext *)(uintptr_t)s; }
static H264Ref *vdpr_ref(uint64_t r) { return (H264Ref *)(uintptr_t)r; }

bool vdpr_history(uint64_t owner)
{
    print_short_term(vdps_context(owner));
    print_long_term(vdps_context(owner));
    return true;
}
bool vdpr_initial_lists(uint64_t h, uint64_t s)
{
    h264_initialise_ref_list(vdps_context(h), vdpr_slice(s));
    return true;
}
bool vdpr_field_lists(uint64_t s)
{
    h264_fill_mbaff_ref_list(vdpr_slice(s));
    return true;
}
bool vdpr_list_size(uint64_t s, uint64_t list, uint64_t *refs, uint64_t *mods)
{
    *refs = vdpr_slice(s)->ref_count[list];
    *mods = vdpr_slice(s)->nb_ref_modifications[list];
    return true;
}
bool vdpr_edit_code(uint64_t s, uint64_t list, uint64_t index, uint64_t *op, uint64_t *arg)
{
    H264SliceContext *sl = vdpr_slice(s);
    *op = sl->ref_modifications[list][index].op;
    *arg = sl->ref_modifications[list][index].val;
    return true;
}
bool vdpr_slot(uint64_t s, uint64_t list, uint64_t index, uint64_t *entry)
{
    *entry = (uintptr_t)&vdpr_slice(s)->ref_list[list][index];
    return true;
}
bool vdpr_fallback(uint64_t h, uint64_t list, uint64_t *entry)
{
    *entry = (uintptr_t)&vdps_context(h)->default_ref[list];
    return true;
}
bool vdpr_origin(uint64_t entry, uint64_t *p, uint64_t *id, uint64_t *mask)
{
    H264Ref *r = vdpr_ref(entry);
    *p = (uintptr_t)r->parent;
    *id = (uint32_t)r->pic_id;
    *mask = (uint32_t)r->reference;
    return true;
}
bool vdpr_attributes(uint64_t p, uint64_t *is_long, uint64_t *gray)
{
    *is_long = vdps_picture(p)->long_ref;
    *gray = vdps_picture(p)->gray;
    return true;
}
bool vdpr_compatible(uint64_t h, uint64_t p) { return !mismatches_ref(vdps_context(h), vdps_picture(p)); }
bool vdpr_empty(uint64_t dst) { memset(vdpr_ref(dst), 0, sizeof(H264Ref)); return true; }
bool vdpr_copy(uint64_t dst, uint64_t src) { *vdpr_ref(dst) = *vdpr_ref(src); return true; }
bool vdpr_assign(uint64_t dst, uint64_t pic, uint64_t field, uint64_t parity)
{
    ref_from_h264pic(vdpr_ref(dst), vdps_picture(pic));
    if (field)
        pic_as_field(vdpr_ref(dst), parity);
    return true;
}
bool vdpr_live(uint64_t entry)
{
    av_assert0(av_buffer_get_ref_count(vdpr_ref(entry)->parent->f->buf[0]) > 0);
    return true;
}
bool vdpr_notice(uint64_t owner, uint64_t code, uint64_t datum)
{
    static const char *const text[] = {
        "abs_diff_pic_num overflow\n", "long_term_pic_idx overflow\n",
        "reference picture missing during reorder\n", "mismatching reference\n",
        "Missing reference picture\n", "Missing reference picture, default is %d\n",
        "replacement of gray gap frame\n",
    };
    AVCodecContext *ctx = vdps_context(owner)->avctx;
    if (code == 5)
        av_log(ctx, AV_LOG_ERROR, text[code], vdpr_ref(datum)->poc);
    else
        av_log(ctx, code == 6 ? AV_LOG_DEBUG : AV_LOG_ERROR, "%s", text[code]);
    return true;
}

int ff_h264_build_ref_list(H264Context *h, H264SliceContext *sl)
{
    uint64_t missing;
    if (!vive_avc_reorder((uintptr_t)h, (uintptr_t)sl, (uint8_t *)h->last_pocs, sizeof(h->last_pocs),
                          HAVE_BIGENDIAN, sl->list_count, (uint32_t)sl->curr_pic_num, sl->max_pic_num,
                          h->picture_structure, FIELD_PICTURE(h), FRAME_MBAFF(h),
                          h->avctx->err_recognition & AV_EF_EXPLODE, (uint32_t)h->noref_gray,
                          h->non_gray, &missing))
        return AVERROR_INVALIDDATA;
    return missing ? -1 : 0;
}
