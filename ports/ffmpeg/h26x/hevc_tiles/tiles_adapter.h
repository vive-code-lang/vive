/* SPDX-License-Identifier: LGPL-2.1-or-later
 * HEVC PPS allocation from FFmpeg, Copyright 2012–2013 Guillaume Martres,
 * Mickael Raulet, Gildas Cocherel, and 2013 Vittorio Giovara.
 */
#include <vive_hevc_tiles.h>

typedef struct ViveHEVCTileTables {
    HEVCPPS *pps;
#define HTILE_COUNT(field) size_t field;
    FF_VIVE_HTILE_TABLES(HTILE_COUNT)
#undef HTILE_COUNT
} ViveHEVCTileTables;

#define HTILE_ACQUIRE(field)                                                      \
    bool ff_vive_htile_alloc_##field(uint64_t handle, uint64_t count, uint64_t *ok) \
    {                                                                            \
        ViveHEVCTileTables *t = (ViveHEVCTileTables *)(uintptr_t)handle;          \
        t->pps->field = av_malloc_array(count, sizeof(*t->pps->field));           \
        t->field = count;                                                        \
        *ok = t->pps->field != NULL;                                             \
        return true;                                                             \
    }
FF_VIVE_HTILE_TABLES(HTILE_ACQUIRE)
#undef HTILE_ACQUIRE

/* These views use the exact allocation or parser-supplied extent. Each
 * current PPS pointer stays in its original FFmpeg field, including on error. */
#define HTILE_VIEW(field) (uint8_t *)t->pps->field, t->field * sizeof(*t->pps->field)

bool ff_vive_htile_axes(uint64_t handle, uint64_t width, uint64_t height, uint64_t uniform)
{
    ViveHEVCTileTables *t = (ViveHEVCTileTables *)(uintptr_t)handle;
    return vive_hevc_tile_axes(width, height, uniform, HAVE_BIGENDIAN,
                               HTILE_VIEW(column_width), HTILE_VIEW(row_height),
                               HTILE_VIEW(col_bd), HTILE_VIEW(row_bd), HTILE_VIEW(col_idxX));
}

bool ff_vive_htile_scan(uint64_t handle, uint64_t width)
{
    ViveHEVCTileTables *t = (ViveHEVCTileTables *)(uintptr_t)handle;
    return vive_hevc_tile_scan(HTILE_VIEW(col_bd), HTILE_VIEW(row_bd), width, HAVE_BIGENDIAN,
                               HTILE_VIEW(ctb_addr_rs_to_ts), HTILE_VIEW(ctb_addr_ts_to_rs), HTILE_VIEW(tile_id));
}

bool ff_vive_htile_origins(uint64_t handle, uint64_t width)
{
    ViveHEVCTileTables *t = (ViveHEVCTileTables *)(uintptr_t)handle;
    return vive_hevc_tile_origins(HTILE_VIEW(col_bd), HTILE_VIEW(row_bd), width, HAVE_BIGENDIAN,
                                  HTILE_VIEW(tile_pos_rs));
}

bool ff_vive_htile_origin(uint64_t handle, uint64_t index)
{
    ViveHEVCTileTables *t = (ViveHEVCTileTables *)(uintptr_t)handle;
    t->pps->min_tb_addr_zs = t->pps->min_tb_addr_zs_tab + index;
    return true;
}

bool ff_vive_htile_transform(uint64_t handle, uint64_t width, uint64_t bits, uint64_t pitch)
{
    ViveHEVCTileTables *t = (ViveHEVCTileTables *)(uintptr_t)handle;
    return vive_hevc_transform_scan(HTILE_VIEW(ctb_addr_rs_to_ts), width, bits, pitch, HAVE_BIGENDIAN,
                                    HTILE_VIEW(min_tb_addr_zs_tab));
}
#undef HTILE_VIEW

static inline int ff_vive_hevc_tile_setup(HEVCPPS *pps, const HEVCSPS *sps)
{
    ViveHEVCTileTables tables = { .pps = pps, .column_width = pps->num_tile_columns,
                                  .row_height = pps->num_tile_rows };
    uint64_t status;
    return vive_hevc_tile_setup((uintptr_t)&tables, pps->num_tile_columns, pps->num_tile_rows,
                                sps->ctb_width, sps->ctb_height, sps->tb_mask,
                                sps->log2_ctb_size, sps->log2_min_tb_size, pps->uniform_spacing_flag,
                                pps->column_width != NULL, pps->row_height != NULL,
                                AVERROR(ENOMEM), AVERROR_INVALIDDATA, &status)
        ? (int)status : AVERROR_INVALIDDATA;
}
