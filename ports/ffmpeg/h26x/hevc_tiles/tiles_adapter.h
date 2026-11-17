/* SPDX-License-Identifier: LGPL-2.1-or-later
 * HEVC PPS allocation from FFmpeg, Copyright 2012–2013 Guillaume Martres,
 * Mickael Raulet, Gildas Cocherel, and 2013 Vittorio Giovara.
 */
#include <vive_hevc_tiles.h>

#define TILE_ARRAY(ptr, count) (uint8_t *)(ptr), (size_t)(count) * sizeof(*(ptr))

static inline int ff_vive_hevc_tile_setup(HEVCPPS *pps, const HEVCSPS *sps)
{
    const int nc = pps->num_tile_columns, nr = pps->num_tile_rows;
    const int w = sps->ctb_width, h = sps->ctb_height, area = w * h;
    const int pitch = sps->tb_mask + 2;
    const int bits = sps->log2_ctb_size - sps->log2_min_tb_size;
    pps->col_bd   = av_malloc_array(nc + 1, sizeof(*pps->col_bd));
    pps->row_bd   = av_malloc_array(nr + 1, sizeof(*pps->row_bd));
    pps->col_idxX = av_malloc_array(w, sizeof(*pps->col_idxX));
    if (!pps->col_bd || !pps->row_bd || !pps->col_idxX)
        return AVERROR(ENOMEM);

    if (pps->uniform_spacing_flag && !pps->column_width) {
        pps->column_width = av_malloc_array(nc, sizeof(*pps->column_width));
        pps->row_height   = av_malloc_array(nr, sizeof(*pps->row_height));
    }
    if (!pps->column_width || !pps->row_height)
        return AVERROR(ENOMEM);
    if (!vive_hevc_tile_axis(w, pps->uniform_spacing_flag, HAVE_BIGENDIAN,
               TILE_ARRAY(pps->column_width, nc), TILE_ARRAY(pps->col_bd, nc + 1)) ||
        !vive_hevc_tile_axis(h, pps->uniform_spacing_flag, HAVE_BIGENDIAN,
               TILE_ARRAY(pps->row_height, nr), TILE_ARRAY(pps->row_bd, nr + 1)) ||
        !vive_hevc_tile_column_index(TILE_ARRAY(pps->col_bd, nc + 1), HAVE_BIGENDIAN,
                                    TILE_ARRAY(pps->col_idxX, w)))
        return AVERROR_INVALIDDATA;

    pps->ctb_addr_rs_to_ts = av_malloc_array(area, sizeof(*pps->ctb_addr_rs_to_ts));
    pps->ctb_addr_ts_to_rs = av_malloc_array(area, sizeof(*pps->ctb_addr_ts_to_rs));
    pps->tile_id           = av_malloc_array(area, sizeof(*pps->tile_id));
    pps->min_tb_addr_zs_tab = av_malloc_array(pitch * pitch, sizeof(*pps->min_tb_addr_zs_tab));
    if (!pps->ctb_addr_rs_to_ts || !pps->ctb_addr_ts_to_rs ||
        !pps->tile_id || !pps->min_tb_addr_zs_tab)
        return AVERROR(ENOMEM);
    if (!vive_hevc_tile_scan(TILE_ARRAY(pps->col_bd, nc + 1), TILE_ARRAY(pps->row_bd, nr + 1),
                             w, HAVE_BIGENDIAN, TILE_ARRAY(pps->ctb_addr_rs_to_ts, area),
                             TILE_ARRAY(pps->ctb_addr_ts_to_rs, area), TILE_ARRAY(pps->tile_id, area)))
        return AVERROR_INVALIDDATA;

    pps->tile_pos_rs = av_malloc_array(nc * nr, sizeof(*pps->tile_pos_rs));
    if (!pps->tile_pos_rs)
        return AVERROR(ENOMEM);
    if (!vive_hevc_tile_origins(TILE_ARRAY(pps->col_bd, nc + 1), TILE_ARRAY(pps->row_bd, nr + 1),
                                w, HAVE_BIGENDIAN, TILE_ARRAY(pps->tile_pos_rs, nc * nr)))
        return AVERROR_INVALIDDATA;
    pps->min_tb_addr_zs = pps->min_tb_addr_zs_tab + pitch + 1;
    return vive_hevc_transform_scan(TILE_ARRAY(pps->ctb_addr_rs_to_ts, area), w, bits, pitch,
               HAVE_BIGENDIAN, TILE_ARRAY(pps->min_tb_addr_zs_tab, pitch * pitch))
        ? 0 : AVERROR_INVALIDDATA;
}

#undef TILE_ARRAY
