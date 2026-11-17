/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_vvc_derived_pps.h"

typedef struct VivePPSDecode {
    VVCParamSets *sets;
    const H266RawPPS *raw;
    const VVCSPS *sps;
    VVCPPS *picture;
} VivePPSDecode;

static inline VivePPSDecode *vpps(uint64_t handle)
{
    return (VivePPSDecode *)(uintptr_t)handle;
}

bool ff_vive_vpps_current(uint64_t job, uint64_t *same)
{
    VivePPSDecode *d = vpps(job);
    const VVCPPS *old = d->sets->pps_list[d->raw->pps_pic_parameter_set_id];
    *same = old && old->r == d->raw;
    return true;
}
bool ff_vive_vpps_unref_syntax(uint64_t handle)
{
    VVCPPS *p = (VVCPPS *)(uintptr_t)handle;
    av_refstruct_unref(&p->r);
    return true;
}
bool ff_vive_vpps_free_grid(uint64_t handle, uint64_t kind)
{
    VVCPPS *p = (VVCPPS *)(uintptr_t)handle;
    void *members[] = { &p->col_bd, &p->row_bd, &p->ctb_to_col_bd, &p->ctb_to_row_bd, &p->ctb_addr_in_slice };
    av_freep(members[kind]);
    return true;
}
static void pps_free(AVRefStructOpaque opaque, void *obj)
{
    av_assert0(vive_vvc_pps_release((uintptr_t)obj));
}
bool ff_vive_vpps_create(uint64_t job, uint64_t *made)
{
    VivePPSDecode *d = vpps(job);
    d->picture = av_refstruct_alloc_ext(sizeof(*d->picture), 0, NULL, pps_free);
    *made = d->picture != NULL;
    return true;
}
bool ff_vive_vpps_retain(uint64_t job)
{
    VivePPSDecode *d = vpps(job);
    av_refstruct_replace(&d->picture->r, d->raw);
    return true;
}
bool ff_vive_vpps_publish(uint64_t job)
{
    VivePPSDecode *d = vpps(job);
    const VVCPPS **slot = &d->sets->pps_list[d->raw->pps_pic_parameter_set_id];
    av_refstruct_unref(slot);
    *slot = d->picture;
    return true;
}
bool ff_vive_vpps_discard(uint64_t job)
{
    av_refstruct_unref(&vpps(job)->picture);
    return true;
}
bool ff_vive_vpps_chroma(uint64_t job)
{
    VivePPSDecode *d = vpps(job);
    VVCPPS *p = d->picture;
    const H266RawPPS *r = d->raw;
    p->chroma_qp_offset[CB - 1] = r->pps_cb_qp_offset;
    p->chroma_qp_offset[CR - 1] = r->pps_cr_qp_offset;
    p->chroma_qp_offset[JCBCR - 1] = r->pps_joint_cbcr_qp_offset_value;
    return vive_vvc_pps_chroma((const uint8_t *)r->pps_cb_qp_offset_list, sizeof(r->pps_cb_qp_offset_list),
        (const uint8_t *)r->pps_cr_qp_offset_list, sizeof(r->pps_cr_qp_offset_list),
        (const uint8_t *)r->pps_joint_cbcr_qp_offset_list, sizeof(r->pps_joint_cbcr_qp_offset_list),
        (uint8_t *)p->chroma_qp_offset_list, sizeof(p->chroma_qp_offset_list));
}
bool ff_vive_vpps_geometry(uint64_t job, uint64_t *width, uint64_t *height, uint64_t *cw, uint64_t *ch,
                           uint64_t *log, uint64_t *min_cb)
{
    VivePPSDecode *d = vpps(job);
    VVCPPS *p = d->picture;
    uint64_t ctb, cb, pu, tu, n32, n64;
    *log = d->sps->ctb_log2_size_y; *min_cb = d->sps->min_cb_size_y;
#define VPP_PROJECT(field) \
    p->field = d->raw->pps_pic_##field##_in_luma_samples; \
    av_assert0(vive_vvc_pps_extent(p->field, *log, d->sps->min_cb_log2_size_y, MIN_PU_LOG2, MIN_TU_LOG2, \
                                  &ctb, &cb, &pu, &tu, &n32, &n64)); \
    p->ctb_##field = ctb; p->min_cb_##field = cb; p->min_pu_##field = pu; p->min_tu_##field = tu; \
    p->field##32 = n32; p->field##64 = n64; *field = p->field
    VPP_PROJECT(width);
    VPP_PROJECT(height);
#undef VPP_PROJECT
    *cw = p->ctb_width; *ch = p->ctb_height;
    p->ctb_count = *cw * *ch;
    return true;
}
bool ff_vive_vpps_shape(uint64_t job, uint64_t *columns, uint64_t *rows, uint64_t *tiles, uint64_t *slices_m1,
                        uint64_t *rect, uint64_t *one, uint64_t *info, uint64_t *delta)
{
    VivePPSDecode *d = vpps(job);
    const H266RawPPS *r = d->raw;
    *columns = r->num_tile_columns; *rows = r->num_tile_rows; *tiles = r->num_tiles_in_pic;
    *slices_m1 = r->pps_num_slices_in_pic_minus1; *rect = r->pps_rect_slice_flag;
    *one = r->pps_single_slice_per_subpic_flag; *info = d->sps->r->sps_subpic_info_present_flag;
    *delta = r->pps_tile_idx_delta_present_flag;
    return true;
}
bool ff_vive_vpps_alloc_grid(uint64_t job, uint64_t kind, uint64_t length, uint64_t *ok)
{
    VVCPPS *p = vpps(job)->picture;
    if (kind == 4) {
        p->ctb_addr_in_slice = av_calloc(length, sizeof(*p->ctb_addr_in_slice));
        *ok = p->ctb_addr_in_slice != NULL;
    } else {
        uint16_t **fields[] = { &p->col_bd, &p->row_bd, &p->ctb_to_col_bd, &p->ctb_to_row_bd };
        *fields[kind] = av_calloc(length, sizeof(uint16_t));
        *ok = *fields[kind] != NULL;
    }
    return true;
}
bool ff_vive_vpps_axis(uint64_t job, uint64_t axis)
{
    VivePPSDecode *d = vpps(job);
    VVCPPS *p = d->picture;
    const H266RawPPS *r = d->raw;
    const uint16_t *sizes[] = { r->col_width_val, r->row_height_val };
    uint16_t *bounds[] = { p->col_bd, p->row_bd };
    uint16_t *owners[] = { p->ctb_to_col_bd, p->ctb_to_row_bd };
    int counts[] = { r->num_tile_columns, r->num_tile_rows };
    int extents[] = { p->ctb_width, p->ctb_height };
    size_t size = sizeof(uint16_t);
    return vive_vvc_pps_axis((const uint8_t *)sizes[axis], counts[axis] * size,
            (uint8_t *)bounds[axis], (counts[axis] + 1) * size,
            (uint8_t *)owners[axis], (extents[axis] + 1) * size, extents[axis], HAVE_BIGENDIAN);
}
bool ff_vive_vpps_tile(uint64_t job, uint64_t tx, uint64_t ty, uint64_t *x, uint64_t *y, uint64_t *w, uint64_t *h)
{
    VivePPSDecode *d = vpps(job);
    *x = d->picture->col_bd[tx]; *y = d->picture->row_bd[ty];
    *w = d->raw->col_width_val[tx]; *h = d->raw->row_height_val[ty];
    return true;
}
bool ff_vive_vpps_boundary(uint64_t job, uint64_t axis, uint64_t index, uint64_t *start)
{
    const VVCPPS *p = vpps(job)->picture;
    const uint16_t *edges[] = { p->col_bd, p->row_bd };
    *start = edges[axis][index];
    return true;
}
bool ff_vive_vpps_append(uint64_t job, uint64_t at, uint64_t x, uint64_t y, uint64_t w, uint64_t h,
                         uint64_t *end, uint64_t *ok)
{
    VVCPPS *p = vpps(job)->picture;
    return vive_vvc_pps_raster((uint8_t *)p->ctb_addr_in_slice, (size_t)p->ctb_count * sizeof(uint32_t),
                               at, x, y, w, h, p->ctb_width, HAVE_BIGENDIAN, end, ok);
}
bool ff_vive_vpps_slice(uint64_t job, uint64_t i, uint64_t *w, uint64_t *h, uint64_t *ctus, uint64_t *delta)
{
    const H266RawPPS *r = vpps(job)->raw;
    *w = r->pps_slice_width_in_tiles_minus1[i]; *h = r->pps_slice_height_in_tiles_minus1[i];
    *ctus = r->slice_height_in_ctus[i]; *delta = (int64_t)r->pps_tile_idx_delta_val[i];
    return true;
}
bool ff_vive_vpps_set_slice(uint64_t job, uint64_t i, uint64_t start, uint64_t count)
{
    VVCPPS *p = vpps(job)->picture;
    p->slice_start_offset[i] = start;
    p->num_ctus_in_slice[i] = count;
    return true;
}
bool ff_vive_vpps_subpic(uint64_t job, uint64_t i, uint64_t *x, uint64_t *y, uint64_t *w, uint64_t *h, uint64_t *treated)
{
    const H266RawSPS *r = vpps(job)->sps->r;
    *x = r->sps_subpic_ctu_top_left_x[i]; *y = r->sps_subpic_ctu_top_left_y[i];
    *w = r->sps_subpic_width_minus1[i]; *h = r->sps_subpic_height_minus1[i];
    *treated = r->sps_subpic_treated_as_pic_flag[i];
    return true;
}
bool ff_vive_vpps_set_subpic(uint64_t job, uint64_t i, uint64_t x, uint64_t y, uint64_t w, uint64_t h)
{
    VVCPPS *p = vpps(job)->picture;
    p->subpic_x[i] = x; p->subpic_y[i] = y;
    p->subpic_width[i] = w; p->subpic_height[i] = h;
    return true;
}
bool ff_vive_vpps_count(uint64_t job, uint64_t *m1)
{
    *m1 = vpps(job)->sps->r->sps_num_subpics_minus1;
    return true;
}
bool ff_vive_vpps_wrap(uint64_t job, uint64_t *enabled, uint64_t *minus)
{
    const H266RawPPS *r = vpps(job)->raw;
    *enabled = r->pps_ref_wraparound_enabled_flag;
    *minus = r->pps_pic_width_minus_wraparound_offset;
    return true;
}
bool ff_vive_vpps_set_wrap(uint64_t job, uint64_t offset)
{
    vpps(job)->picture->ref_wraparound_offset = offset;
    return true;
}
static int decode_pps(VVCParamSets *ps, const H266RawPPS *r)
{
    VivePPSDecode job = { ps, r, ps->sps_list[r->pps_seq_parameter_set_id] };
    uint8_t seen[VVC_MAX_TILES_PER_AU];
    uint64_t status;
    av_assert0(vive_vvc_pps_decode((uintptr_t)&job, seen, sizeof(seen), (int64_t)AVERROR(ENOMEM), &status));
    return (int32_t)status;
}
