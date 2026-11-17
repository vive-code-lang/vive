/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdbool.h>
#include <stdint.h>

typedef struct HEVCEntryRow {
    HEVCLocalContext *lc;
    const HEVCContext *s;
    const HEVCLayerContext *l;
    const HEVCPPS *pps;
    const HEVCSPS *sps;
    const uint8_t *data;
    size_t size;
} HEVCEntryRow;

bool vive_hevc_decode_row(uint64_t, uint64_t, uint64_t, uint64_t *);
static inline HEVCEntryRow *hrow(uint64_t job) { return (HEVCEntryRow *)(uintptr_t)job; }

static int hevc_entry_row(HEVCLocalContext *lc, const HEVCContext *s,
                          const uint8_t *data, size_t size, int row, int wave)
{
    HEVCEntryRow job = { lc, s, &s->layers[s->cur_layer], s->pps, s->pps->sps, data, size };
    uint64_t status;
    return vive_hevc_decode_row((uintptr_t)&job, row, wave, &status) ? (int32_t)status : AVERROR_INVALIDDATA;
}

static int hls_decode_entry(HEVCContext *s, GetBitContext *gb)
{
    return hevc_entry_row(&s->local_ctx[0], s, gb->buffer + s->sh.data_offset,
                          get_bits_bytesize(gb, 1) - s->sh.data_offset, 0, 0);
}

static int hls_decode_entry_wpp(AVCodecContext *avctx, void *locals, int row, int thread)
{
    HEVCLocalContext *lc = &((HEVCLocalContext *)locals)[thread];
    const HEVCContext *s = lc->parent;
    return hevc_entry_row(lc, s, s->data + s->sh.offset[row], s->sh.size[row], row, 1);
}

bool ff_vive_hrow_dimensions(uint64_t job, uint64_t *width, uint64_t *height,
                             uint64_t *shift, uint64_t *columns, uint64_t *count)
{
    const HEVCSPS *s = hrow(job)->sps;
    *width = s->width; *height = s->height; *shift = s->log2_ctb_size;
    *columns = s->ctb_width; *count = s->ctb_size;
    return true;
}

bool ff_vive_hrow_slice(uint64_t job, uint64_t *start, uint64_t *first, uint64_t *last,
                        uint64_t *sync, uint64_t *tiles, uint64_t *delay)
{
    HEVCEntryRow *j = hrow(job);
    *start = j->s->sh.slice_ctb_addr_rs; *first = j->lc->parent->sh.slice_addr;
    *last = j->s->sh.num_entry_point_offsets;
    *sync = j->pps->entropy_coding_sync_enabled_flag; *tiles = j->pps->tiles_enabled_flag;
    *delay = SHIFT_CTB_WPP;
    return true;
}

bool ff_vive_hrow_ts(uint64_t job, uint64_t rs, uint64_t *ts)
{
    *ts = hrow(job)->pps->ctb_addr_rs_to_ts[rs];
    return true;
}

bool ff_vive_hrow_rs(uint64_t job, uint64_t ts, uint64_t *rs)
{
    *rs = hrow(job)->pps->ctb_addr_ts_to_rs[ts];
    return true;
}

bool ff_vive_hrow_tile(uint64_t job, uint64_t ts, uint64_t *id)
{
    *id = hrow(job)->pps->tile_id[ts];
    return true;
}

bool ff_vive_hrow_slice_at(uint64_t job, uint64_t rs, uint64_t *origin)
{
    *origin = (uint32_t)hrow(job)->l->tab_slice_address[rs];
    return true;
}

bool ff_vive_hrow_label(uint64_t job, uint64_t rs, uint64_t origin)
{
    hrow(job)->l->tab_slice_address[rs] = (int32_t)origin;
    return true;
}

bool ff_vive_hrow_column(uint64_t job, uint64_t col, uint64_t *width)
{
    const HEVCPPS *pps = hrow(job)->pps;
    *width = pps->column_width[pps->col_idxX[col]];
    return true;
}

bool ff_vive_hrow_end_x(uint64_t job, uint64_t x)
{
    hrow(job)->lc->end_of_tiles_x = x;
    return true;
}

bool ff_vive_hrow_qp(uint64_t job)
{
    hrow(job)->lc->first_qp_group = 1;
    return true;
}

bool ff_vive_hrow_neighbours(uint64_t job, uint64_t bottom, uint64_t edges, uint64_t left,
                             uint64_t up, uint64_t right, uint64_t diagonal)
{
    HEVCLocalContext *lc = hrow(job)->lc;
    lc->end_of_tiles_y = bottom; lc->boundary_flags = edges;
    lc->ctb_left_flag = left; lc->ctb_up_flag = up;
    lc->ctb_up_right_flag = right; lc->ctb_up_left_flag = diagonal;
    return true;
}

bool ff_vive_hrow_init_worker(uint64_t job)
{
    HEVCEntryRow *j = hrow(job);
    ff_init_cabac_decoder(&j->lc->cc, j->data, j->size);
    return true;
}

bool ff_vive_hrow_await(uint64_t job, uint64_t row, uint64_t progress)
{
    ff_thread_progress_await(&hrow(job)->s->wpp_progress[row], progress);
    return true;
}

bool ff_vive_hrow_report(uint64_t job, uint64_t row, uint64_t progress)
{
    ff_thread_progress_report(&hrow(job)->s->wpp_progress[row], progress);
    return true;
}

bool ff_vive_hrow_error(uint64_t job, uint64_t *error)
{
    *error = atomic_load((atomic_int *)&hrow(job)->s->wpp_err);
    return true;
}

bool ff_vive_hrow_stop(uint64_t job)
{
    atomic_store((atomic_int *)&hrow(job)->s->wpp_err, 1);
    return true;
}

bool ff_vive_hrow_cabac(uint64_t job, uint64_t ts, uint64_t wave, uint64_t *status)
{
    HEVCEntryRow *j = hrow(job);
    *status = (uint32_t)ff_hevc_cabac_init(j->lc, j->pps, ts, j->data, j->size, wave);
    return true;
}

bool ff_vive_hrow_sao(uint64_t job, uint64_t col, uint64_t line)
{
    HEVCEntryRow *j = hrow(job);
    hls_sao_param(j->lc, j->l, j->pps, j->sps, col, line);
    return true;
}

bool ff_vive_hrow_filter_options(uint64_t job, uint64_t rs)
{
    HEVCEntryRow *j = hrow(job);
    j->l->deblock[rs].beta_offset = j->s->sh.beta_offset;
    j->l->deblock[rs].tc_offset = j->s->sh.tc_offset;
    j->l->filter_slice_edges[rs] = j->s->sh.slice_loop_filter_across_slices_enabled_flag;
    return true;
}

bool ff_vive_hrow_tree(uint64_t job, uint64_t x, uint64_t y, uint64_t shift, uint64_t *status)
{
    HEVCEntryRow *j = hrow(job);
    *status = (uint32_t)hls_coding_quadtree(j->lc, j->l, j->pps, j->sps, x, y, shift, 0);
    return true;
}

bool ff_vive_hrow_save(uint64_t job, uint64_t next)
{
    HEVCEntryRow *j = hrow(job);
    ff_hevc_save_states(j->lc, j->pps, next);
    return true;
}

bool ff_vive_hrow_filters(uint64_t job, uint64_t x, uint64_t y, uint64_t size)
{
    HEVCEntryRow *j = hrow(job);
    ff_hevc_hls_filters(j->lc, j->l, j->pps, x, y, size);
    return true;
}

bool ff_vive_hrow_final(uint64_t job, uint64_t x, uint64_t y, uint64_t size)
{
    HEVCEntryRow *j = hrow(job);
    ff_hevc_hls_filter(j->lc, j->l, j->pps, x, y, size);
    return true;
}
