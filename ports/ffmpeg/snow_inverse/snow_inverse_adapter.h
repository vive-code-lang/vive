/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_SNOW_INVERSE_LOCAL
#include VIVE_SNOW_INVERSE_LOCAL
#else
#include "snow_inverse.h"
#endif
#include "pool_adapter.h"

typedef struct SnowInverseRows {
    DWTCompose *levels;
    slice_buffer *pool;
    IDWTELEM *base, *temp;
    SnowDWTContext *dsp;
} SnowInverseRows;

static SnowInverseRows *vsi_rows(uint64_t handle) { return (SnowInverseRows *)(uintptr_t)handle; }
static IDWTELEM *vsi_ptr(uint64_t row) { return (IDWTELEM *)(uintptr_t)row; }
bool vsi_source_row(uint64_t h, uint64_t line, uint64_t *row)
{
    SnowInverseRows *r = vsi_rows(h);
    *row = (uintptr_t)(r->pool ? slice_buffer_get_line(r->pool, (int)line) : r->base + (ptrdiff_t)line);
    return true;
}
bool vsi_cached_pair(uint64_t h, uint64_t level, uint64_t pair, uint64_t *a, uint64_t *b)
{
    DWTCompose *c = &vsi_rows(h)->levels[level];
    *a = (uintptr_t)(pair ? c->b2 : c->b0); *b = (uintptr_t)(pair ? c->b3 : c->b1);
    return true;
}
bool vsi_store_pair(uint64_t h, uint64_t level, uint64_t pair, uint64_t a, uint64_t b)
{
    DWTCompose *c = &vsi_rows(h)->levels[level];
    if (pair) { c->b2 = vsi_ptr(a); c->b3 = vsi_ptr(b); }
    else      { c->b0 = vsi_ptr(a); c->b1 = vsi_ptr(b); }
    return true;
}
bool vsi_cursor(uint64_t h, uint64_t level, uint64_t *y) { *y = vsi_rows(h)->levels[level].y; return true; }
bool vsi_save_cursor(uint64_t h, uint64_t level, uint64_t y)
{
    vsi_rows(h)->levels[level].y = (int)y;
    return true;
}
bool vsi_lift(uint64_t a, uint64_t b, uint64_t c, uint64_t width, uint64_t kind, uint64_t stage)
{
    size_t n = width * sizeof(IDWTELEM);
    return vive_snow_inverse_lift((const uint8_t *)vsi_ptr(a), n, (const uint8_t *)vsi_ptr(c), n,
                                  (uint8_t *)vsi_ptr(b), n, width, kind, stage, HAVE_BIGENDIAN);
}
bool vsi_horizontal(uint64_t h, uint64_t row, uint64_t width, uint64_t kind)
{
    size_t n = width * sizeof(IDWTELEM);
    return vive_snow_inverse_row((uint8_t *)vsi_ptr(row), n, (uint8_t *)vsi_rows(h)->temp, n,
                                 width, kind, HAVE_BIGENDIAN);
}
bool vsi_dsp_horizontal(uint64_t h, uint64_t row, uint64_t width)
{
    SnowInverseRows *r = vsi_rows(h);
    r->dsp->horizontal_compose97i(vsi_ptr(row), r->temp, width);
    return true;
}
bool vsi_dsp_vertical(uint64_t h, uint64_t a, uint64_t b, uint64_t c,
                      uint64_t d, uint64_t e, uint64_t f, uint64_t width)
{
    vsi_rows(h)->dsp->vertical_compose97i(vsi_ptr(a), vsi_ptr(b), vsi_ptr(c), vsi_ptr(d),
                                          vsi_ptr(e), vsi_ptr(f), width);
    return true;
}
static void snow_horizontal_compose97i(IDWTELEM *data, IDWTELEM *work, int width)
{
    size_t n = width * sizeof(*data);
    vive_snow_inverse_row((uint8_t *)data, n, (uint8_t *)work, n, width, DWT_97, HAVE_BIGENDIAN);
}
static void snow_vertical_compose97i(IDWTELEM *a, IDWTELEM *b, IDWTELEM *c, IDWTELEM *d,
                                     IDWTELEM *e, IDWTELEM *f, int width)
{
    size_t n = width * sizeof(*a);
    vive_snow_inverse_vertical97((const uint8_t *)a, n, (const uint8_t *)f, n, (uint8_t *)b, n,
                                 (uint8_t *)c, n, (uint8_t *)d, n, (uint8_t *)e, n,
                                 width, HAVE_BIGENDIAN);
}
void ff_spatial_idwt_buffered_init(DWTCompose *cs, slice_buffer *sb, int width, int height,
                                    int stride_line, int type, int levels)
{
    SnowInverseRows rows = { .levels = cs, .pool = sb };
    vive_snow_inverse_begin((uintptr_t)&rows, height, stride_line, type, levels);
}
void ff_spatial_idwt_buffered_slice(SnowDWTContext *dsp, DWTCompose *cs, slice_buffer *sb,
                                    IDWTELEM *temp, int width, int height, int stride_line,
                                    int type, int levels, int y)
{
    SnowInverseRows rows = { .levels = cs, .pool = sb, .temp = temp, .dsp = dsp };
    vive_snow_inverse_slice((uintptr_t)&rows, width, height, stride_line, type, levels, y, 1);
}
void ff_spatial_idwt(IDWTELEM *buffer, IDWTELEM *temp, int width, int height,
                     int stride, int type, int levels)
{
    DWTCompose states[MAX_DECOMPOSITIONS];
    SnowInverseRows rows = { .levels = states, .base = buffer, .temp = temp };
    vive_snow_inverse_picture((uintptr_t)&rows, width, height, stride, type, levels);
}

#include "snow_inverse_dsp.h"
void ff_vive_snow_compose97_packed_row(IDWTELEM *row, IDWTELEM *work, int width)
{
    size_t size = width * sizeof(*row);
    vive_snow_inverse_packed_row((uint8_t *)row, size, (uint8_t *)work, size, width, HAVE_BIGENDIAN);
}
void ff_vive_snow_compose97_packed_vertical(IDWTELEM *a, IDWTELEM *b, IDWTELEM *c, IDWTELEM *d,
                                            IDWTELEM *e, IDWTELEM *f, int width)
{
    size_t n = width * sizeof(*a);
    vive_snow_inverse_packed_vertical((const uint8_t *)a, n, (const uint8_t *)f, n, (uint8_t *)b, n,
                                      (uint8_t *)c, n, (uint8_t *)d, n, (uint8_t *)e, n,
                                      width, HAVE_BIGENDIAN);
}
