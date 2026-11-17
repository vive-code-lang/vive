/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_vvc_ctu_driver.h"

static VVCLocalContext *vcd_context(uint64_t job)
{
    return (VVCLocalContext *)(uintptr_t)job;
}

bool ff_vive_vcd_layout(uint64_t job, uint64_t rx, uint64_t ry, uint64_t *log, uint64_t *size,
                        uint64_t *col, uint64_t *row, uint64_t *next_col, uint64_t *next_row,
                        uint64_t *count, uint64_t *intra, uint64_t *dual, uint64_t *sync)
{
    const VVCLocalContext *lc = vcd_context(job);
    const VVCPPS *pps = lc->fc->ps.pps;
    const VVCSPS *sps = lc->fc->ps.sps;
    *log = sps->ctb_log2_size_y;
    *size = sps->ctb_size_y;
    *col = pps->ctb_to_col_bd[rx]; *next_col = pps->ctb_to_col_bd[rx + 1];
    *row = pps->ctb_to_row_bd[ry]; *next_row = pps->ctb_to_row_bd[ry + 1];
    *count = lc->sc->sh.num_ctus_in_curr_slice;
    *intra = IS_I(lc->sc->sh.r);
    *dual = sps->r->sps_qtbtt_dual_tree_intra_flag;
    *sync = sps->r->sps_entropy_coding_sync_enabled_flag;
    return true;
}

bool ff_vive_vcd_history(uint64_t job, uint64_t first)
{
    EntryPoint *ep = vcd_context(job)->ep;
    ep->num_hmvp = 0; ep->num_hmvp_ibc = 0; ep->is_first_qg = first;
    return true;
}

bool ff_vive_vcd_bind(uint64_t job, uint64_t at)
{
    VVCLocalContext *lc = vcd_context(job);
    lc->coeffs = lc->fc->tab.coeffs + at;
    lc->cu = NULL;
    return true;
}

bool ff_vive_vcd_cabac(uint64_t job, uint64_t index, uint64_t rx, uint64_t ry)
{
    ff_vvc_cabac_init(vcd_context(job), index, rx, ry);
    return true;
}

bool ff_vive_vcd_neighbours(uint64_t job, uint64_t x, uint64_t y, uint64_t rx, uint64_t ry, uint64_t rs)
{
    ff_vvc_decode_neighbour(vcd_context(job), x, y, rx, ry, rs);
    return true;
}

bool ff_vive_vcd_offsets(uint64_t job)
{
    VVCLocalContext *lc = vcd_context(job);
    memset(lc->parse.chroma_qp_offset, 0, sizeof(lc->parse.chroma_qp_offset));
    return true;
}

bool ff_vive_vcd_sao(uint64_t job, uint64_t rx, uint64_t ry)
{
    hls_sao(vcd_context(job), rx, ry);
    return true;
}

bool ff_vive_vcd_alf(uint64_t job, uint64_t rx, uint64_t ry)
{
    alf_params(vcd_context(job), rx, ry);
    return true;
}

bool ff_vive_vcd_deblock(uint64_t job, uint64_t rx, uint64_t ry)
{
    deblock_params(vcd_context(job), rx, ry);
    return true;
}

bool ff_vive_vcd_dual(uint64_t job, uint64_t x, uint64_t y, uint64_t size, uint64_t *status)
{
    *status = dual_tree_implicit_qt_split(vcd_context(job), x, y, size, 0);
    return true;
}

bool ff_vive_vcd_single(uint64_t job, uint64_t x, uint64_t y, uint64_t size, uint64_t *status)
{
    *status = hls_coding_tree(vcd_context(job), x, y, size, size, 1, 1, 0, 0, 0, 0, 0,
                              SPLIT_NONE, SINGLE_TREE, MODE_TYPE_ALL);
    return true;
}

bool ff_vive_vcd_terminate(uint64_t job, uint64_t kind, uint64_t *bit)
{
    static int (*const decode[])(VVCLocalContext *) = {
        NULL, ff_vvc_end_of_slice_flag_decode, ff_vvc_end_of_tile_one_bit, ff_vvc_end_of_subset_one_bit
    };
    *bit = decode[kind](vcd_context(job));
    return true;
}

bool ff_vive_vcd_dependencies(uint64_t job, uint64_t rs)
{
    ctu_get_pred(vcd_context(job), rs);
    return true;
}

bool ff_vive_vcd_first(uint64_t head, uint64_t *cu)
{
    *cu = (uintptr_t)*(CodingUnit **)(uintptr_t)head;
    return true;
}

bool ff_vive_vcd_unlink(uint64_t head, uint64_t handle, uint64_t *tu)
{
    CodingUnit *cu = (CodingUnit *)(uintptr_t)handle;
    *(CodingUnit **)(uintptr_t)head = cu->next;
    *tu = (uintptr_t)cu->tus.head;
    return true;
}

bool ff_vive_vcd_drop_tu(uint64_t ch, uint64_t th, uint64_t *next)
{
    CodingUnit *cu = (CodingUnit *)(uintptr_t)ch;
    TransformUnit *tu = (TransformUnit *)(uintptr_t)th;
    cu->tus.head = tu->next;
    *next = (uintptr_t)tu->next;
    av_refstruct_unref(&tu);
    return true;
}

bool ff_vive_vcd_drop_cu(uint64_t handle)
{
    CodingUnit *cu = (CodingUnit *)(uintptr_t)handle;
    cu->tus.tail = NULL;
    av_refstruct_unref(&cu);
    return true;
}

int ff_vvc_coding_tree_unit(VVCLocalContext *lc, const int index, const int rs, const int rx, const int ry)
{
    uint64_t result;
    av_assert0(vive_vvc_ctu_decode((uintptr_t)lc, index, rs, rx, ry, (uint64_t)AVERROR_INVALIDDATA, &result));
    return (int)(int64_t)result;
}

void ff_vvc_decode_neighbour(VVCLocalContext *lc, const int x, const int y, const int rx, const int ry, const int rs)
{
    const VVCFrameContext *fc = lc->fc;
    const VVCSPS *sps = fc->ps.sps;
    const VVCPPS *pps = fc->ps.pps;
    const int si = lc->sc->sh.r->curr_subpic_idx;
    uint64_t ex, ey, flags, left, up, corner, right;
    av_assert0(vive_vvc_ctu_neighbours((const uint8_t *)pps->ctb_to_col_bd, (pps->ctb_width + 1u) * sizeof(*pps->ctb_to_col_bd),
              (const uint8_t *)pps->ctb_to_row_bd, (pps->ctb_height + 1u) * sizeof(*pps->ctb_to_row_bd),
              (const uint8_t *)fc->tab.slice_idx, (size_t)pps->ctb_count * sizeof(*fc->tab.slice_idx),
              rx, ry, rs, x, y, sps->ctb_size_y, pps->width, pps->height, pps->ctb_width,
              sps->r->sps_subpic_ctu_top_left_x[si], sps->r->sps_subpic_ctu_top_left_y[si], HAVE_BIGENDIAN,
              &ex, &ey, &flags, &left, &up, &corner, &right));
    lc->end_of_tiles_x = ex; lc->end_of_tiles_y = ey; lc->boundary_flags = flags;
    lc->ctb_left_flag = left; lc->ctb_up_flag = up;
    lc->ctb_up_left_flag = corner; lc->ctb_up_right_flag = right;
}

void ff_vvc_set_neighbour_available(VVCLocalContext *lc, const int x, const int y, const int w, const int h)
{
    uint64_t left, up, corner, base, right;
    av_assert0(vive_vvc_cu_neighbours(x, y, w, lc->fc->ps.sps->ctb_log2_size_y, lc->ctb_left_flag,
                                     lc->ctb_up_flag, lc->ctb_up_left_flag, lc->ctb_up_right_flag,
                                     lc->end_of_tiles_x, &left, &up, &corner, &base, &right));
    lc->na.cand_left = left; lc->na.cand_up = up; lc->na.cand_up_left = corner;
    lc->na.cand_up_right_sap = base; lc->na.cand_up_right = right;
}

void ff_vvc_ctu_free_cus(CodingUnit **cus)
{
    av_assert0(vive_vvc_ctu_release((uintptr_t)cus));
}

int ff_vvc_get_qPy(const VVCFrameContext *fc, const int x, const int y)
{
    const VVCPPS *pps = fc->ps.pps;
    uint64_t value;
    av_assert0(vive_vvc_ctu_qp((const uint8_t *)fc->tab.qp[LUMA], (size_t)pps->min_cb_width * pps->min_cb_height,
                               x, y, fc->ps.sps->min_cb_log2_size_y, pps->min_cb_width, &value));
    return (int)(int64_t)value;
}

void ff_vvc_ep_init_stat_coeff(EntryPoint *ep, const int depth, const int rice)
{
    av_assert0(vive_vvc_ctu_rice_initial((uint8_t *)ep->stat_coeff, sizeof(ep->stat_coeff),
                                        depth, rice, HAVE_BIGENDIAN));
}
