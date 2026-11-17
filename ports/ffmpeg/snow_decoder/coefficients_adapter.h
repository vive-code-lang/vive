/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct SnowBandRows {
    SubBand *band;
    slice_buffer *pool;
} SnowBandRows;

static size_t vsdc_bytes(const SubBand *b)
{
    return b ? ((size_t)(b->width + 1) * b->height + 1) * sizeof(*b->x_coeff) : 0;
}
bool vsdc_code(uint64_t h, uint64_t band, uint64_t offset, uint64_t kind, uint64_t arg, uint64_t *v)
{
    SnowContext *s = vsd_context(h);
    SubBand *b = (SubBand *)(uintptr_t)band;
    *v = (uint32_t)snow_read(&s->c, (uint8_t *)b->state + offset, kind, (int)arg);
    return true;
}
bool vsdc_damage(uint64_t h)
{
    av_log(vsd_context(h)->avctx, AV_LOG_ERROR, "Coefficient damaged\n");
    return true;
}
static void unpack_coeffs(SnowContext *s, SubBand *b, SubBand *parent, int orientation)
{
    vive_snow_unpack_coefficients(parent ? (const uint8_t *)parent->x_coeff : NULL, vsdc_bytes(parent),
                                  (const uint8_t *)ff_quant3bA, 256, (uint8_t *)b->x_coeff, vsdc_bytes(b),
                                  (uintptr_t)s, (uintptr_t)b, b->width, b->height, parent ? parent->width : 0,
                                  HAVE_BIGENDIAN);
}
bool vsdc_row(uint64_t h, uint64_t y, uint64_t *p)
{
    SnowBandRows *r = (SnowBandRows *)(uintptr_t)h;
    SubBand *b = r->band;
    *p = (uintptr_t)(slice_buffer_get_line(r->pool, y * b->stride_line + b->buf_y_offset) + b->buf_x_offset);
    return true;
}
bool vsdc_expand(uint64_t h, uint64_t p, uint64_t index, uint64_t width, uint64_t mul, uint64_t add,
                 uint64_t shift, uint64_t *next)
{
    SubBand *b = ((SnowBandRows *)(uintptr_t)h)->band;
    return vive_snow_expand_row((const uint8_t *)b->x_coeff, vsdc_bytes(b), (uint8_t *)(uintptr_t)p,
                                width * sizeof(IDWTELEM), index, width, mul, add, shift, HAVE_BIGENDIAN, next);
}
bool vsdc_quant(uint64_t p, uint64_t width, uint64_t mul, uint64_t add, uint64_t shift)
{
    return vive_snow_dequantize_row((uint8_t *)(uintptr_t)p, width * sizeof(IDWTELEM),
                                    width, mul, add, shift, HAVE_BIGENDIAN);
}
bool vsdc_corr(uint64_t last, uint64_t p, uint64_t w, uint64_t y, uint64_t median)
{
    return vive_snow_correlate_row((const uint8_t *)(uintptr_t)last, last ? w * sizeof(IDWTELEM) : 0,
                                   (uint8_t *)(uintptr_t)p, w * sizeof(IDWTELEM), w, y, median, HAVE_BIGENDIAN);
}
static int snow_project(SnowContext *s, SubBand *b, slice_buffer *pool, int mode, int start, int end,
                        int index, int median)
{
    SnowBandRows rows = {b, pool};
    uint64_t next = index;
    vive_snow_project_band(ff_qexp, QROOT, (uintptr_t)&rows, mode, start, end, b->width,
                           index, (uint32_t)s->qlog, (uint32_t)b->qlog, (uint32_t)s->qbias,
                           b->ibuf == s->spatial_idwt_buffer, median, QEXPSHIFT, &next);
    return (int)next;
}
