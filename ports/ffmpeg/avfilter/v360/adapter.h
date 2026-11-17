/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "v360.h"
#include "libavutil/intfloat.h"

static int checked_project(const V360Context *s, int i, int j, int width, int height, float *vec)
{
    uint64_t x, y, z, visible;
    av_assert0(vive_v360_project(s->out, i, j, width, height, av_float2int(s->flat_range[0]),
                                 av_float2int(s->flat_range[1]), av_float2int(s->h_fov), av_float2int(s->v_fov),
                                 &x, &y, &z, &visible));
    vec[0] = av_int2float(x); vec[1] = av_int2float(y); vec[2] = av_int2float(z);
    return visible;
}

static int checked_unproject(const V360Context *s, const float *vec, int width, int height,
                             int16_t u[4][4], int16_t v[4][4], float *du, float *dv)
{
    uint64_t fraction_u, fraction_v, visible;
    av_assert0(vive_v360_unproject((uint8_t *)u, 16 * sizeof(int16_t), (uint8_t *)v, 16 * sizeof(int16_t),
                                   s->in, av_float2int(vec[0]), av_float2int(vec[1]), av_float2int(vec[2]),
                                   width, height, av_float2int(s->iflat_range[0]), av_float2int(s->iflat_range[1]),
                                   av_float2int(s->ih_fov), av_float2int(s->iv_fov), HAVE_BIGENDIAN,
                                   &fraction_u, &fraction_v, &visible));
    *du = av_int2float(fraction_u);
    *dv = av_int2float(fraction_v);
    return visible;
}

#define V360_VIEW(array) (const uint8_t *)(array), sizeof(array)

static int checked_cube_project(const V360Context *s, int i, int j, int width, int height, float *vec)
{
    uint64_t x, y, z;
    av_assert0(vive_v360_cube_project(V360_VIEW(s->out_cubemap_direction_order), V360_VIEW(s->out_cubemap_face_rotation),
                                      s->out, i, j, width, height, s->fout_pad, av_float2int(s->out_pad),
                                      HAVE_BIGENDIAN, &x, &y, &z));
    vec[0] = av_int2float(x); vec[1] = av_int2float(y); vec[2] = av_int2float(z);
    return 1;
}

static int checked_cube_unproject(const V360Context *s, const float *vec, int width, int height,
                                  int16_t u[4][4], int16_t v[4][4], float *du, float *dv)
{
    uint64_t a, b;
    av_assert0(vive_v360_cube_unproject(V360_VIEW(s->in_cubemap_face_order), V360_VIEW(s->in_cubemap_face_rotation),
                                        (uint8_t *)u, 16 * sizeof(int16_t), (uint8_t *)v, 16 * sizeof(int16_t),
                                        s->in, av_float2int(vec[0]), av_float2int(vec[1]), av_float2int(vec[2]),
                                        width, height, s->fin_pad, av_float2int(s->in_pad), HAVE_BIGENDIAN, &a, &b));
    *du = av_int2float(a); *dv = av_int2float(b);
    return 1;
}

static int checked_atlas_project(const V360Context *s, int i, int j, int width, int height, float *vec)
{
    uint64_t x, y, z, visible;
    av_assert0(vive_v360_atlas_project(s->out, i, j, width, height, av_float2int(s->flat_range[0]),
                                       av_float2int(s->flat_range[1]), s->fout_pad, av_float2int(s->out_pad),
                                       &x, &y, &z, &visible));
    vec[0] = av_int2float(x); vec[1] = av_int2float(y); vec[2] = av_int2float(z);
    return visible;
}

static int checked_atlas_unproject(const V360Context *s, const float *vec, int width, int height,
                                   int16_t u[4][4], int16_t v[4][4], float *du, float *dv)
{
    uint64_t a, b;
    av_assert0(vive_v360_atlas_unproject(V360_VIEW(s->in_cubemap_face_order), V360_VIEW(s->in_cubemap_face_rotation),
                                         (uint8_t *)u, 16 * sizeof(int16_t), (uint8_t *)v, 16 * sizeof(int16_t),
                                         s->in, av_float2int(vec[0]), av_float2int(vec[1]), av_float2int(vec[2]),
                                         width, height, av_float2int(s->iflat_range[0]), av_float2int(s->iflat_range[1]),
                                         s->fin_pad, av_float2int(s->in_pad), HAVE_BIGENDIAN, &a, &b));
    *du = av_int2float(a); *dv = av_int2float(b);
    return 1;
}

bool ff_v360_project_view(uint64_t raw, uint64_t i, uint64_t j, uint64_t w, uint64_t h,
                          uint64_t *x, uint64_t *y, uint64_t *z, uint64_t *visible)
{
    V360Context *s = (V360Context *)(uintptr_t)raw;
    float vector[3];
    *visible = s->out_transform(s, i, j, w, h, vector);
    *x = av_float2int(vector[0]); *y = av_float2int(vector[1]); *z = av_float2int(vector[2]);
    return true;
}

bool ff_v360_unproject_view(uint64_t raw, uint64_t x, uint64_t y, uint64_t z, uint64_t w, uint64_t h,
                            uint64_t transpose, uint8_t *xy, size_t xy_size, uint64_t *du, uint64_t *dv, uint64_t *visible)
{
    V360Context *s = (V360Context *)(uintptr_t)raw;
    XYRemap *map = (XYRemap *)xy;
    float vector[3] = { av_int2float(x), av_int2float(y), av_int2float(z) }, a, b;
    *visible = s->in_transform(s, vector, w, h, transpose ? map->v : map->u, transpose ? map->u : map->v, &a, &b);
    *du = av_float2int(a); *dv = av_float2int(b);
    return true;
}

static int checked_build_map(AVFilterContext *ctx, void *arg, int index, int workers)
{
    V360Context *s = ctx->priv;
    SliceXYRemap *r = &s->slice_remap[index];
    XYRemap xy;
    uint8_t scratch[32];
    for (int p = 0; p < s->nb_allocated; p++) {
        int w = s->pr_width[p], h = s->pr_height[p];
        int first = h * index / workers, last = h * (index + 1) / workers;
        size_t span = (size_t)(last-first) * s->uv_linesize[p] * s->elements * sizeof(int16_t);
        uint8_t *mask = p == 0 ? r->mask : NULL;
        size_t mask_span = mask ? (size_t)(last-first) * w * s->mask_size : 0;
        av_assert0(vive_v360_map_plane((uint8_t *)r->u[p], span, (uint8_t *)r->v[p], span,
                                       (uint8_t *)r->ker[p], r->ker[p] ? span : 0, mask, mask_span,
                                       (uint8_t *)&xy, sizeof(xy.u) + sizeof(xy.v), scratch, sizeof(scratch),
                                       V360_VIEW(s->rot_quaternion), V360_VIEW(s->output_mirror_modifier),
                                       (uintptr_t)s, first, last, w, h, s->inplanewidth[p], s->inplaneheight[p],
                                       s->uv_linesize[p], s->elements, s->interp, s->out_transpose, s->in_transpose,
                                       s->ih_flip, s->iv_flip, av_float2int(s->h_offset), av_float2int(s->v_offset),
                                       s->mask_size, s->max_value, HAVE_BIGENDIAN));
    }
    return 0;
}

static void checked_rotation(float yaw, float pitch, float roll, float q[2][4], const int order[3])
{
    av_assert0(vive_v360_rotation((uint8_t *)q, 8 * sizeof(float), (const uint8_t *)order, 3 * sizeof(int),
                                  av_float2int(yaw), av_float2int(pitch), av_float2int(roll), HAVE_BIGENDIAN));
}

bool ff_v360_source_pixel(uint64_t address, uint64_t offset, uint64_t bytes, uint64_t *pixel)
{
    const uint8_t *p = (const uint8_t *)(uintptr_t)address + (ptrdiff_t)offset;
    *pixel = bytes == 1 ? *p : *(const uint16_t *)p;
    return true;
}

#define V360_LINE(taps, bytes) \
static void checked_line_##taps##_##bytes(uint8_t *dst, int width, const uint8_t *src, ptrdiff_t stride, \
                                          const int16_t *u, const int16_t *v, const int16_t *weights) \
{ \
    size_t span = (size_t)width * taps * sizeof(*u); \
    av_assert0(vive_v360_remap_row(dst, (size_t)width * bytes, (const uint8_t *)u, span, \
                                   (const uint8_t *)v, span, (const uint8_t *)weights, \
                                   taps == 1 ? 0 : span, (uintptr_t)src, width, stride, taps, bytes, HAVE_BIGENDIAN)); \
}
V360_LINE(1, 1)
V360_LINE(1, 2)
V360_LINE(4, 1)
V360_LINE(4, 2)
V360_LINE(9, 1)
V360_LINE(9, 2)
V360_LINE(16, 1)
V360_LINE(16, 2)
#undef V360_LINE

void ff_v360_init(V360Context *s, int depth)
{
    static void (*const lines[4][2])(uint8_t *, int, const uint8_t *, ptrdiff_t,
                                     const int16_t *, const int16_t *, const int16_t *) = {
        { checked_line_1_1, checked_line_1_2 }, { checked_line_4_1, checked_line_4_2 },
        { checked_line_9_1, checked_line_9_2 }, { checked_line_16_1, checked_line_16_2 },
    };
    uint64_t side, samples, size;
    av_assert0(vive_v360_interpolation(s->interp, &side, &samples, &size));
    s->remap_line = lines[side - 1][depth > 8];
}

typedef struct V360Job {
    V360Context *s;
    ThreadData *frames;
    const SliceXYRemap *r;
    const uint8_t *src, *mask;
    uint8_t *dst;
    ptrdiff_t in_stride, out_stride;
    int plane, map;
} V360Job;

bool ff_v360_plane_view(uint64_t job, uint64_t eye, uint64_t plane, uint64_t *height, uint64_t *has_mask)
{
    V360Job *j = (V360Job *)(uintptr_t)job;
    V360Context *s = j->s;
    int bytes = s->mask_size;
    j->plane = plane;
    j->map = s->map[plane];
    j->in_stride = j->frames->in->linesize[plane];
    j->out_stride = j->frames->out->linesize[plane];
    j->src = j->frames->in->data[plane] + eye * (s->in_offset_h[plane] * j->in_stride + s->in_offset_w[plane] * bytes);
    j->dst = j->frames->out->data[plane] + eye * (s->out_offset_h[plane] * j->out_stride + s->out_offset_w[plane] * bytes);
    j->mask = plane == 3 ? j->r->mask : NULL;
    *has_mask = j->mask != NULL;
    *height = s->pr_height[plane];
    return true;
}

bool ff_v360_map_line(uint64_t job, uint64_t y, uint64_t table_row)
{
    V360Job *j = (V360Job *)(uintptr_t)job;
    size_t base = table_row * j->s->uv_linesize[j->plane] * j->s->elements;
    const int16_t *k = j->r->ker[j->map];
    j->s->remap_line(j->dst + (ptrdiff_t)y * j->out_stride, j->s->pr_width[j->plane], j->src, j->in_stride,
                     j->r->u[j->map] + base, j->r->v[j->map] + base, k ? k + base : NULL);
    return true;
}

bool ff_v360_mask_line(uint64_t job, uint64_t y, uint64_t table_row)
{
    V360Job *j = (V360Job *)(uintptr_t)job;
    size_t span = j->s->pr_width[j->plane] * j->s->mask_size;
    memcpy(j->dst + (ptrdiff_t)y * j->out_stride, j->mask + table_row * span, span);
    return true;
}

static int checked_remap(AVFilterContext *ctx, void *arg, int index, int workers)
{
    V360Context *s = ctx->priv;
    V360Job job = { .s = s, .frames = arg, .r = &s->slice_remap[index] };
    return vive_v360_remap_slice((uintptr_t)&job, index, workers,
                                 1 + (s->out_stereo > STEREO_2D), s->nb_planes) ? 0 : AVERROR_BUG;
}
