/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <scaling_abi.h>
#include "libavutil/film_grain_params.h"

static AVFilmGrainAOMParams *afgs1_curves(uint64_t model)
{
    return &((AVFilmGrainParams *)(uintptr_t)model)->codec.aom;
}

static uint8_t (*afgs1_points(uint64_t model, uint64_t plane))[2]
{
    AVFilmGrainAOMParams *a = afgs1_curves(model);
    return plane ? a->uv_points[plane - 1] : a->y_points;
}

bool ff_vive_afgs1_point_count(uint64_t model, uint64_t plane, uint64_t *n)
{
    const AVFilmGrainAOMParams *a = afgs1_curves(model);
    *n = plane ? a->num_uv_points[plane - 1] : a->num_y_points;
    return true;
}

bool ff_vive_afgs1_set_point_count(uint64_t model, uint64_t plane, uint64_t n)
{
    AVFilmGrainAOMParams *a = afgs1_curves(model);
    if (plane)
        a->num_uv_points[plane - 1] = n;
    else
        a->num_y_points = n;
    return true;
}

bool ff_vive_afgs1_point(uint64_t model, uint64_t plane, uint64_t i, uint64_t *x, uint64_t *y)
{
    const uint8_t *point = afgs1_points(model, plane)[i];
    *x = point[0]; *y = point[1];
    return true;
}

bool ff_vive_afgs1_set_point(uint64_t model, uint64_t plane, uint64_t i, uint64_t x, uint64_t y)
{
    uint8_t *point = afgs1_points(model, plane)[i];
    point[0] = x; point[1] = y;
    return true;
}

bool ff_vive_afgs1_chroma_from_luma(uint64_t model, uint64_t enabled)
{
    afgs1_curves(model)->chroma_scaling_from_luma = enabled;
    return true;
}

bool ff_vive_afgs1_inherit_uv_mix(uint64_t model, uint64_t reference, uint64_t plane)
{
    AVFilmGrainAOMParams *a = afgs1_curves(model);
    const AVFilmGrainAOMParams *ref = afgs1_curves(reference);
    const int uv = plane - 1;
    a->uv_mult[uv] = ref->uv_mult[uv];
    a->uv_mult_luma[uv] = ref->uv_mult_luma[uv];
    a->uv_offset[uv] = ref->uv_offset[uv];
    return true;
}
