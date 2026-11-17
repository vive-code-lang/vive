/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stddef.h>
#include "vive_vvc_palette.h"

typedef struct VVCPaletteDecoder {
    VVCLocalContext *lc;
    TransformUnit *unit;
} VVCPaletteDecoder;
static av_always_inline VVCPaletteDecoder *vpl(uint64_t handle)
{
    return (VVCPaletteDecoder *)(uintptr_t)handle;
}

bool ff_vive_vpl_unit(uint64_t handle, uint64_t *ok, uint64_t *width, uint64_t *height)
{
    VVCPaletteDecoder *d = vpl(handle);
    CodingUnit *cu = d->lc->cu;
    d->unit = add_tu(d->lc->fc, cu, cu->x0, cu->y0, cu->cb_width, cu->cb_height);
    *ok = d->unit != NULL; *width = cu->cb_width; *height = cu->cb_height;
    return true;
}
bool ff_vive_vpl_shift(uint64_t handle, uint64_t c, uint64_t *hs, uint64_t *vs)
{
    const VVCSPS *sps = vpl(handle)->lc->fc->ps.sps;
    *hs = sps->hshift[c]; *vs = sps->vshift[c];
    return true;
}
bool ff_vive_vpl_block(uint64_t handle, uint64_t c, uint64_t w, uint64_t h, uint64_t *block)
{
    VVCPaletteDecoder *d = vpl(handle);
    *block = (uintptr_t)add_tb(d->unit, d->lc, d->unit->x0, d->unit->y0, w, h, c);
    return true;
}
bool ff_vive_vpl_mark(uint64_t handle, uint64_t block)
{
    set_tb_size(vpl(handle)->lc->fc, (const TransformBlock *)(uintptr_t)block);
    return true;
}

#define VPL_READ0(bridge, reader)                                                  \
bool ff_vive_vpl_##bridge(uint64_t handle, uint64_t *out)                           \
{ *out = (int64_t)ff_vvc_##reader(vpl(handle)->lc); return true; }
#define VPL_READ1(bridge, reader)                                                  \
bool ff_vive_vpl_##bridge(uint64_t handle, uint64_t arg, uint64_t *out)             \
{ *out = (int64_t)ff_vvc_##reader(vpl(handle)->lc, arg); return true; }
VPL_READ0(present, palette_escape_val_present_flag)
VPL_READ0(transpose, palette_transpose_flag)
VPL_READ0(above, copy_above_palette_indices_flag)
VPL_READ1(run, palette_predictor_run)
VPL_READ1(count, num_signalled_palette_entries)
VPL_READ1(value, new_palette_entries)
VPL_READ1(escape, palette_escape_val)
#undef VPL_READ0
#undef VPL_READ1

bool ff_vive_vpl_copy_run(uint64_t handle, uint64_t prev, uint64_t last, uint64_t pos, uint64_t *bit)
{
    *bit = ff_vvc_run_copy_flag(vpl(handle)->lc, prev, last, pos);
    return true;
}
bool ff_vive_vpl_code_index(uint64_t handle, uint64_t maximum, uint64_t adjust, uint64_t *value)
{
    *value = ff_vvc_palette_idx_idc(vpl(handle)->lc, maximum, adjust);
    return true;
}
bool ff_vive_vpl_qp_state(uint64_t handle, uint64_t *delta, uint64_t *have_delta,
                         uint64_t *chroma, uint64_t *have_chroma)
{
    const VVCLocalContext *lc = vpl(handle)->lc;
    *delta = lc->fc->ps.pps->r->pps_cu_qp_delta_enabled_flag;
    *have_delta = lc->parse.is_cu_qp_delta_coded;
    *chroma = lc->sc->sh.r->sh_cu_chroma_qp_offset_enabled_flag;
    *have_chroma = lc->parse.is_cu_chroma_qp_offset_coded;
    return true;
}
bool ff_vive_vpl_luma_qp(uint64_t handle, uint64_t delta, uint64_t *status)
{
    VVCLocalContext *lc = vpl(handle)->lc;
    *status = (int64_t)set_qp_y(lc, lc->cu->x0, lc->cu->y0, delta);
    return true;
}
bool ff_vive_vpl_chroma_offset(uint64_t handle)
{
    chroma_qp_offset_decode(vpl(handle)->lc, 0, 1);
    return true;
}
bool ff_vive_vpl_chroma_qp(uint64_t handle)
{
    set_qp_c(vpl(handle)->lc);
    return true;
}
bool ff_vive_vpl_raster(uint64_t handle, uint64_t *w, uint64_t *h, uint64_t *count)
{
    const TransformUnit *tu = vpl(handle)->lc->cu->tus.head;
    *w = tu->tbs[0].tb_width; *h = tu->tbs[0].tb_height; *count = tu->nb_tbs;
    return true;
}
bool ff_vive_vpl_paint(uint64_t handle, const uint8_t *palettes, size_t palette_bytes,
                       const uint8_t *work, size_t work_bytes, uint64_t block, uint64_t first,
                       uint64_t last, uint64_t lw, uint64_t lh, uint64_t transpose, uint64_t width,
                       uint64_t escape, uint64_t span, uint64_t invalid, uint64_t *status)
{
    VVCLocalContext *lc = vpl(handle)->lc;
    TransformUnit *tu = lc->cu->tus.head;
    TransformBlock *tb = &tu->tbs[block];
    const VVCSPS *sps = lc->fc->ps.sps;
    int c = tb->c_idx, base = tu->tbs[0].c_idx;
    int scale = ff_vvc_palette_derive_scale(lc, tu, tb);
    const uint8_t *entries = palettes + c * sizeof(Palette) + offsetof(Palette, entries);
    return vive_vvc_palette_paint(handle, entries, sizeof(lc->cu->plt[0].entries), work + span,
                work_bytes - span, (uint8_t *)tb->coeffs, (size_t)tb->tb_width * tb->tb_height << sps->pixel_shift,
                first, last, lw, lh, transpose, width, sps->hshift[c] - sps->hshift[base],
                sps->vshift[c] - sps->vshift[base], tb->tb_width, sps->bit_depth, escape, scale,
                HAVE_BIGENDIAN, invalid, status);
}

static int hls_palette_coding(VVCLocalContext *lc, const VVCTreeType tree_type)
{
    VVCPaletteDecoder d = { .lc = lc };
    uint8_t work[2 * MAX_PALETTE_CU_SIZE * MAX_PALETTE_CU_SIZE];
    uint64_t status;
    const VVCSPS *sps = lc->fc->ps.sps;
    av_assert0(vive_vvc_palette_decode((uintptr_t)&d,
            (uint8_t *)lc->cu->plt, sizeof(lc->cu->plt), (uint8_t *)lc->ep->pp, sizeof(lc->ep->pp),
            work, sizeof(work), tree_type, sps->r->sps_chroma_format_idc, IS_I(lc->sc->sh.r),
            sps->r->sps_qtbtt_dual_tree_intra_flag, sps->bit_depth, sizeof(Palette), offsetof(Palette, entries),
            HAVE_BIGENDIAN, VVC_MAX_NUM_PALETTE_PREDICTOR_SIZE,
            (uint32_t)AVERROR(ENOMEM), (uint32_t)AVERROR_INVALIDDATA, &status));
    return (int32_t)status;
}
