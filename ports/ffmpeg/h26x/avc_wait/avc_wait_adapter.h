/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_AVC_WAIT_LOCAL
#include VIVE_AVC_WAIT_LOCAL
#else
#include "vive_avc_wait.h"
#endif

static H264SliceContext *vdpw_slice(uint64_t handle) { return (H264SliceContext *)(uintptr_t)handle; }

bool vdpw_subpartition(uint64_t slice, uint64_t index, uint64_t *kind)
{
    *kind = (uint32_t)vdpw_slice(slice)->sub_mb_type[index];
    return true;
}

bool vdpw_motion(uint64_t slice, uint64_t list, uint64_t cache, uint64_t *ref, uint64_t *dy,
                 uint64_t *progress, uint64_t *structure)
{
    H264SliceContext *sl = vdpw_slice(slice);
    int index = sl->ref_cache[list][cache];
    H264Ref *r = &sl->ref_list[list][index];
    *ref = index;
    *dy = (uint16_t)sl->mv_cache[list][cache][1];
    *progress = (uintptr_t)r->parent->tf.progress;
    *structure = r->reference;
    return true;
}

bool vdpw_reference(uint64_t slice, uint64_t list, uint64_t ref, uint64_t *pic, uint64_t *structure,
                    uint64_t *field_picture)
{
    H264Ref *r = &vdpw_slice(slice)->ref_list[list][ref];
    *pic = (uintptr_t)r->parent;
    *structure = r->reference;
    *field_picture = r->parent->field_picture;
    return true;
}

bool vdpw_await(uint64_t pic, uint64_t row, uint64_t field)
{
    const H264Picture *p = (const H264Picture *)(uintptr_t)pic;
    ff_thread_await_progress(&p->tf, (int32_t)(uint32_t)row, field);
    return true;
}

static void await_references(const H264Context *h, H264SliceContext *sl)
{
    uint8_t rows[2 * 48 * 2];
    vive_avc_wait_references(rows, sizeof(rows), (uintptr_t)sl, h->cur_pic.mb_type[sl->mb_xy],
                             (uint32_t)sl->mb_y, h->mb_height, MB_FIELD(sl), MB_MBAFF(sl),
                             h->picture_structure, FIELD_PICTURE(h), (uintptr_t)h->cur_pic.tf.progress,
                             sl->list_count);
}
