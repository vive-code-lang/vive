/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/avassert.h"
#include "libavutil/error.h"
#include "libavutil/refstruct.h"
#include "libavcodec/vvc/ps.h"

int stock_decode_pps(VVCParamSets *, const H266RawPPS *);
int checked_decode_pps(VVCParamSets *, const H266RawPPS *);
int pps_refuse_allocation(void);
static int fail_at, calls, released;
int pps_refuse_allocation(void) { return ++calls == fail_at; }
static void count_release(AVRefStructOpaque opaque, void *object) { released++; }

static int match(const VVCPPS *a, const VVCPPS *b)
{
    if (!a || !b) return a == b;
    VVCPPS x = *a, y = *b;
    x.col_bd = y.col_bd = x.row_bd = y.row_bd = NULL;
    x.ctb_to_col_bd = y.ctb_to_col_bd = x.ctb_to_row_bd = y.ctb_to_row_bd = NULL;
    x.ctb_addr_in_slice = y.ctb_addr_in_slice = NULL;
    if (memcmp(&x, &y, sizeof(x))) return 0;
#define SAME_ARRAY(name, count) (!memcmp(a->name, b->name, (count) * sizeof(*a->name)))
    return SAME_ARRAY(col_bd, a->r->num_tile_columns + 1) &&
           SAME_ARRAY(row_bd, a->r->num_tile_rows + 1) &&
           SAME_ARRAY(ctb_to_col_bd, a->ctb_width + 1) &&
           SAME_ARRAY(ctb_to_row_bd, a->ctb_height + 1) &&
           SAME_ARRAY(ctb_addr_in_slice, a->ctb_count);
#undef SAME_ARRAY
}

static H266RawSPS rsps;
static VVCSPS sps;
static VVCParamSets original, candidate;
static void subpicture(int i, int x, int y, int w, int h, int separate)
{
    rsps.sps_subpic_ctu_top_left_x[i] = x; rsps.sps_subpic_ctu_top_left_y[i] = y;
    rsps.sps_subpic_width_minus1[i] = w - 1; rsps.sps_subpic_height_minus1[i] = h - 1;
    rsps.sps_subpic_treated_as_pic_flag[i] = separate;
}
enum Layout { RASTER, WHOLE_PICTURE, TILE_ROWS, TILE_SPLIT, BACKWARD, SUBPICTURES, HALF_TILE,
              DUPLICATE, OMITTED, OVERRUN, LARGE, LAYOUTS };

static H266RawPPS *picture(enum Layout kind, int seed)
{
    H266RawPPS *r = av_refstruct_alloc_ext(sizeof(*r), 0, NULL, count_release);
    av_assert0(r);
    sps.r = &rsps;
    sps.ctb_log2_size_y = 5 + seed % 3; sps.min_cb_log2_size_y = 2 + seed % 3;
    sps.min_cb_size_y = 1 << sps.min_cb_log2_size_y;
    int cols = 2 + seed % 3, rows = 1 + seed % 3;
    if (kind == HALF_TILE || kind == OVERRUN || kind == LARGE) cols = rows = 1;
    r->num_tile_columns = cols; r->num_tile_rows = rows; r->num_tiles_in_pic = cols * rows;
    int cw = 0, ch = 0;
    for (int i = 0; i < cols; i++) cw += r->col_width_val[i] = kind == LARGE ? 257 : 1 + (seed+i) % 4;
    for (int i = 0; i < rows; i++) ch += r->row_height_val[i] = kind == LARGE ? 256 : 2 + (seed+i*3) % 6;
    r->pps_pic_width_in_luma_samples = (cw << sps.ctb_log2_size_y) - seed % 7;
    r->pps_pic_height_in_luma_samples = (ch << sps.ctb_log2_size_y) - seed % 5;
    r->pps_ref_wraparound_enabled_flag = seed & 1; r->pps_pic_width_minus_wraparound_offset = seed % 4;
    r->pps_cb_qp_offset = -3; r->pps_cr_qp_offset = 2; r->pps_joint_cbcr_qp_offset_value = 4;
    for (int i = 0; i < 6; i++) {
        r->pps_cb_qp_offset_list[i] = i - 5; r->pps_cr_qp_offset_list[i] = 5 - i;
        r->pps_joint_cbcr_qp_offset_list[i] = i - 2;
    }
    rsps.sps_subpic_info_present_flag = rsps.sps_num_subpics_minus1 = 0;
    subpicture(0, 0, 0, cw, ch, 1);
    r->pps_rect_slice_flag = kind != RASTER;
    int n = 1;
    if (kind == WHOLE_PICTURE || kind == LARGE) {
        r->pps_single_slice_per_subpic_flag = 1;
    } else if (kind == TILE_ROWS) {
        n = rows;
        for (int i = 0; i < n; i++) r->pps_slice_width_in_tiles_minus1[i] = cols - 1;
    } else if (kind == TILE_SPLIT) {
        n = 0;
        for (int y = 0; y < rows; y++) for (int x = 0; x < cols; x++) {
            r->slice_height_in_ctus[n++] = 1;
            r->slice_height_in_ctus[n++] = r->row_height_val[y] - 1;
        }
    } else if (kind == BACKWARD || kind == DUPLICATE || kind == OMITTED) {
        n = r->num_tiles_in_pic - (kind == OMITTED);
        r->pps_tile_idx_delta_present_flag = 1;
        int index = 0;
        for (int i = 0; i < n; i++) {
            int next = kind == DUPLICATE ? 0 : n-1-i;
            r->slice_height_in_ctus[i] = r->row_height_val[index / cols];
            r->pps_tile_idx_delta_val[i] = next - index;
            index = next;
        }
    } else if (kind == SUBPICTURES || kind == HALF_TILE) {
        r->pps_single_slice_per_subpic_flag = rsps.sps_subpic_info_present_flag = 1;
        if (kind == SUBPICTURES) {
            n = 2; rsps.sps_num_subpics_minus1 = 1;
            subpicture(0, 0, 0, r->col_width_val[0], ch, seed & 1);
            subpicture(1, r->col_width_val[0], 0, cw-r->col_width_val[0], ch, !(seed & 1));
        } else subpicture(0, 0, 0, cw, ch-1, 1);
    } else if (kind == OVERRUN) r->slice_height_in_ctus[0] = ch + 1;
    r->pps_num_slices_in_pic_minus1 = n - 1;
    return r;
}

static int compare(const H266RawPPS *raw, int failure, int *allocations)
{
    const VVCPPS *before_a = original.pps_list[0], *before_b = candidate.pps_list[0];
    fail_at = failure; calls = 0;
    int a = stock_decode_pps(&original, raw);
    *allocations = calls; calls = 0;
    int b = checked_decode_pps(&candidate, raw);
    if (a != b || *allocations != calls || !match(original.pps_list[0], candidate.pps_list[0]) ||
        (a < 0 && (original.pps_list[0] != before_a || candidate.pps_list[0] != before_b))) {
        fprintf(stderr, "decode: status %d/%d, allocations %d/%d, fault %d\n", a, b, *allocations, calls, failure);
        exit(1);
    }
    return a;
}

int main(void)
{
    int geometries = 0, faults = 0, cache_hits = 0, rejected = 0, calls_made;
    original.sps_list[0] = candidate.sps_list[0] = &sps;
    for (int seed = 0; seed < 64; seed++) for (int kind = 0; kind < LAYOUTS; kind++) {
        H266RawPPS *raw = picture(kind, seed);
        int malformed = kind == DUPLICATE || kind == OMITTED || kind == OVERRUN;
        for (int error = 1; error <= 6; error++) {
            av_assert0(compare(raw, error, &calls_made) == AVERROR(ENOMEM));
            faults++;
        }
        int status = compare(raw, 0, &calls_made);
        av_assert0(status == (malformed ? AVERROR(ENOMEM) : 0));
        if (malformed) rejected++;
        else {
            av_assert0(compare(raw, 1, &calls_made) == 0 && calls_made == 0);
            cache_hits++;
        }
        geometries++;
        av_refstruct_unref(&raw);
    }
    av_refstruct_unref(&original.pps_list[0]);
    av_refstruct_unref(&candidate.pps_list[0]);
    av_assert0(released == geometries);
    printf("%d PPS geometries, %d malformed replacements, %d cache hits, %d allocation failures; all %d raw objects released\n",
           geometries, rejected, cache_hits, faults, released);
    return 0;
}
