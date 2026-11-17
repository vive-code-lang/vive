/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <compose_abi.h>

#ifndef VIVE_AOM_COMPOSE_CALLBACK
#define VIVE_AOM_COMPOSE_CALLBACK
typedef struct FFViveAOMRows {
    void (*apply)(struct FFViveAOMRows *, int row);
} FFViveAOMRows;

bool ff_vive_aom_compose_row(uint64_t job, uint64_t row)
{
    FFViveAOMRows *rows = (void *)(uintptr_t)job;
    rows->apply(rows, (int)row);
    return true;
}
#endif

typedef struct FUNC(FFViveAOMWork) {
    FFViveAOMRows rows;
    AVFrame *out;
    const AVFrame *in;
    const AVFilmGrainParams *params;
    int sx, sy, depth;
    entry field[3][GRAIN_HEIGHT + 1][GRAIN_WIDTH];
    uint8_t scale[3][SCALING_SIZE];
} FUNC(FFViveAOMWork);

static void FUNC(compose_row)(FFViveAOMRows *rows, int row)
{
    FUNC(FFViveAOMWork) *s = (void *)rows;
#if BIT_DEPTH > 8
    const int bitdepth = s->depth;
#endif
    FUNC(apply_grain_row)(s->out, s->in, s->sx, s->sy, s->scale, s->field, s->params,
                          row HBD_CALL);
}

static int FUNC(apply_film_grain)(AVFrame *out, const AVFrame *in,
                                  const AVFilmGrainParams *params HBD_DECL)
{
    const AVFilmGrainAOMParams *a = &params->codec.aom;
    const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(out->format);
    FUNC(FFViveAOMWork) s;
    size_t field_size = GRAIN_HEIGHT * sizeof(s.field[0][0]);
    size_t scale_size = 1U << bitdepth;
    s.rows.apply = FUNC(compose_row);
    s.out = out;
    s.in = in;
    s.params = params;
    s.sx = d->log2_chroma_w;
    s.sy = d->log2_chroma_h;
    s.depth = bitdepth;

    /* The stack has three disjoint grain fields and three scaling curves.
     * They stay live for every reconstruction row in this synchronous call. */
#define RO_BYTES(p) (const uint8_t *)(p), sizeof(p)
    av_assert0(vive_aom_grain_compose(
        (uint8_t *)s.field[0], field_size, (uint8_t *)s.field[1], field_size, (uint8_t *)s.field[2], field_size,
        s.scale[0], scale_size, s.scale[1], scale_size, s.scale[2], scale_size,
        RO_BYTES(a->ar_coeffs_y), RO_BYTES(a->ar_coeffs_uv[0]), RO_BYTES(a->ar_coeffs_uv[1]),
        RO_BYTES(a->y_points), RO_BYTES(a->uv_points[0]), RO_BYTES(a->uv_points[1]),
        (uintptr_t)&s.rows, out->height, a->num_y_points, a->num_uv_points[0], a->num_uv_points[1],
        a->chroma_scaling_from_luma, s.sx, s.sy, bitdepth, HAVE_BIGENDIAN, params->seed,
        a->grain_scale_shift, a->ar_coeff_lag, a->ar_coeff_shift));
#undef RO_BYTES
    return 0;
}
