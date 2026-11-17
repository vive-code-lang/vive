/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include "libavcodec/hevc/ps.c"

static void axis(unsigned *sizes, int count, int extent)
{
    for (int i = 0; i < count; i++)
        sizes[i] = 1;
    for (int i = count; i < extent; i++)
        sizes[(i * 3 + 1) % count]++;
}

static void emit(const void *p, size_t count)
{
    if (fwrite(p, sizeof(int), count, stdout) != count)
        exit(1);
}

static int exercise(int w, int h, int nc, int nr, int bits, int spacing, size_t limit,
                    unsigned *completed)
{
    HEVCSPS s = { .ctb_width = w, .ctb_height = h, .tb_mask = (1 << bits) - 1,
                  .log2_ctb_size = bits + 2, .log2_min_tb_size = 2 };
    HEVCPPS p = { .num_tile_columns = nc, .num_tile_rows = nr,
                  .uniform_spacing_flag = spacing != 0 };
    if (spacing != 1) {
        p.column_width = av_malloc_array(nc, sizeof(*p.column_width));
        p.row_height = av_malloc_array(nr, sizeof(*p.row_height));
        if (!p.column_width || !p.row_height)
            return 1;
        axis(p.column_width, nc, w);
        axis(p.row_height, nr, h);
    }
    av_max_alloc(limit);
    const int status = setup_pps(NULL, NULL, &p, &s);
    av_max_alloc(INT_MAX);
    const void *arrays[] = { p.col_bd, p.row_bd, p.col_idxX, p.column_width, p.row_height,
                             p.ctb_addr_rs_to_ts, p.ctb_addr_ts_to_rs, p.tile_id,
                             p.min_tb_addr_zs_tab, p.tile_pos_rs };
    const size_t sizes[] = { nc + 1, nr + 1, w, nc, nr, w * h, w * h, w * h,
                             (s.tb_mask + 2) * (s.tb_mask + 2), nc * nr };
    int allocation_mask = 0;
    for (int i = 0; i < FF_ARRAY_ELEMS(arrays); i++)
        allocation_mask |= !!arrays[i] << i;
    emit(&status, 1);
    emit(&allocation_mask, 1);
    if (status == 0) {
        const int map_offset = p.min_tb_addr_zs - p.min_tb_addr_zs_tab;
        (*completed)++;
        emit(&map_offset, 1);
        for (int i = 0; i < FF_ARRAY_ELEMS(arrays); i++)
            emit(arrays[i], sizes[i]);
    }
    hevc_pps_free((AVRefStructOpaque){0}, &p);
    return 0;
}

int main(void)
{
    const int dimensions[][2] = { { 1, 1 }, { 2, 1 }, { 1, 9 }, { 7, 5 },
                                  { 17, 13 }, { 24, 15 } };
    const int limits[] = { 4, 31, 90, 768, INT_MAX };
    unsigned cases = 0, completed = 0;
    for (int d = 0; d < FF_ARRAY_ELEMS(dimensions); d++) {
        int w = dimensions[d][0], h = dimensions[d][1];
        for (int nc = 1; nc <= w; nc += FFMAX(1, w / 3))
            for (int nr = 1; nr <= h; nr += FFMAX(1, h / 3))
                for (int bits = 0; bits <= 4; bits++)
                    for (int spacing = 0; spacing <= 2; spacing++)
                        for (int i = 0; i < FF_ARRAY_ELEMS(limits); i++) {
                            if (exercise(w, h, nc, nr, bits, spacing, limits[i], &completed))
                                return 1;
                            cases++;
                        }
    }
    fprintf(stderr, "%u geometry cases (%u complete, %u allocation failures)\n",
            cases, completed, cases - completed);
    return fflush(stdout) != 0;
}
