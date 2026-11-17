/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_afgs1.h>
#include <h26x_bit_context.h>
#include <scaling_adapter.h>

typedef struct FFViveAFGS1Sets {
    AVFilmGrainAFGS1Params *sets;
    AVFrame *frame;
    AVFilmGrainParams *model;
    size_t model_size;
} FFViveAFGS1Sets;

static FFViveAFGS1Sets *afgs_sets(uint64_t job)
{
    return (FFViveAFGS1Sets *)(uintptr_t)job;
}

static AVFilmGrainParams *afgs_params(uint64_t model)
{
    return (AVFilmGrainParams *)(uintptr_t)model;
}

bool ff_vive_afgs1_enable(uint64_t job, uint64_t value)
{
    afgs_sets(job)->sets->enable = value;
    return true;
}

bool ff_vive_afgs1_present(uint64_t job, uint64_t index, uint64_t *present)
{
    *present = !!afgs_sets(job)->sets->sets[index];
    return true;
}

bool ff_vive_afgs1_drop(uint64_t job, uint64_t index)
{
    av_buffer_unref(&afgs_sets(job)->sets->sets[index]);
    return true;
}

bool ff_vive_afgs1_alloc(uint64_t job, uint64_t *model)
{
    FFViveAFGS1Sets *s = afgs_sets(job);
    s->model = av_film_grain_params_alloc(&s->model_size);
    *model = (uintptr_t)s->model;
    return true;
}

bool ff_vive_afgs1_free(uint64_t job)
{
    av_freep(&afgs_sets(job)->model);
    return true;
}

bool ff_vive_afgs1_store(uint64_t job, uint64_t index, uint64_t *ok)
{
    FFViveAFGS1Sets *s = afgs_sets(job);
    AVBufferRef *ref = av_buffer_create((uint8_t *)s->model, s->model_size, NULL, NULL, 0);
    s->sets->sets[index] = ref;
    if (ref)
        s->model = NULL;
    *ok = !!ref;
    return true;
}

bool ff_vive_afgs1_attach_ref(uint64_t job, uint64_t index, uint64_t *ok)
{
    FFViveAFGS1Sets *s = afgs_sets(job);
    *ok = !!av_frame_side_data_add(&s->frame->side_data, &s->frame->nb_side_data,
                                   AV_FRAME_DATA_FILM_GRAIN_PARAMS, &s->sets->sets[index],
                                   AV_FRAME_SIDE_DATA_FLAG_NEW_REF);
    return true;
}

bool ff_vive_afgs1_seed(uint64_t model, uint64_t seed)
{
    AVFilmGrainParams *p = afgs_params(model);
    p->type = AV_FILM_GRAIN_PARAMS_AV1;
    p->seed = seed;
    return true;
}

bool ff_vive_afgs1_dimensions(uint64_t model, uint64_t w, uint64_t h, uint64_t sx, uint64_t sy)
{
    AVFilmGrainParams *p = afgs_params(model);
    p->width = w; p->height = h;
    p->subsampling_x = sx; p->subsampling_y = sy;
    return true;
}

bool ff_vive_afgs1_colour(uint64_t model, uint64_t luma, uint64_t chroma, uint64_t pri,
                         uint64_t trc, uint64_t spc, uint64_t range)
{
    AVFilmGrainParams *p = afgs_params(model);
    p->bit_depth_luma = luma; p->bit_depth_chroma = chroma;
    p->color_primaries = pri; p->color_trc = trc; p->color_space = spc; p->color_range = range;
    return true;
}

bool ff_vive_afgs1_limits(uint64_t *pri, uint64_t *trc, uint64_t *spc)
{
    *pri = AVCOL_PRI_NB; *trc = AVCOL_TRC_NB; *spc = AVCOL_SPC_NB;
    return true;
}

bool ff_vive_afgs1_counts(uint64_t model, uint64_t *y, uint64_t *u, uint64_t *v, uint64_t *from_luma)
{
    const AVFilmGrainAOMParams *a = &afgs_params(model)->codec.aom;
    *y = a->num_y_points; *u = a->num_uv_points[0]; *v = a->num_uv_points[1];
    *from_luma = a->chroma_scaling_from_luma;
    return true;
}

bool ff_vive_afgs1_ar(uint64_t model, uint64_t scaling, uint64_t lag)
{
    AVFilmGrainAOMParams *a = &afgs_params(model)->codec.aom;
    a->scaling_shift = scaling;
    a->ar_coeff_lag = lag;
    return true;
}

bool ff_vive_afgs1_coeff_y(uint64_t model, uint64_t i, uint64_t value)
{
    afgs_params(model)->codec.aom.ar_coeffs_y[i] = value;
    return true;
}

bool ff_vive_afgs1_coeff_uv(uint64_t model, uint64_t uv, uint64_t i, uint64_t value)
{
    afgs_params(model)->codec.aom.ar_coeffs_uv[uv][i] = value;
    return true;
}

bool ff_vive_afgs1_shifts(uint64_t model, uint64_t ar, uint64_t grain)
{
    AVFilmGrainAOMParams *a = &afgs_params(model)->codec.aom;
    a->ar_coeff_shift = ar; a->grain_scale_shift = grain;
    return true;
}

bool ff_vive_afgs1_mix(uint64_t model, uint64_t uv, uint64_t mult, uint64_t luma, uint64_t offset)
{
    AVFilmGrainAOMParams *a = &afgs_params(model)->codec.aom;
    a->uv_mult[uv] = mult; a->uv_mult_luma[uv] = luma; a->uv_offset[uv] = offset;
    return true;
}

bool ff_vive_afgs1_flags(uint64_t model, uint64_t overlap, uint64_t limited)
{
    AVFilmGrainAOMParams *a = &afgs_params(model)->codec.aom;
    a->overlap_flag = overlap; a->limit_output_range = limited;
    return true;
}

int ff_aom_parse_film_grain_sets(AVFilmGrainAFGS1Params *sets, const uint8_t *payload, int size)
{
    GetBitContext bits;
    int ret = init_get_bits8(&bits, payload, size);
    if (ret < 0)
        return ret;
    FFViveH26xBits input = ff_vive_h26x_bits(&bits);
    FFViveAFGS1Sets s = { .sets = sets };
    uint64_t status;
    if (vive_afgs1_parse(input.data, input.bytes, (uintptr_t)&s, input.limit,
                        (int64_t)AVERROR_INVALIDDATA, &status))
        return (int)status;
    av_free(s.model);
    ff_aom_uninit_film_grain_params(sets);
    return AVERROR_INVALIDDATA;
}

int ff_aom_attach_film_grain_sets(const AVFilmGrainAFGS1Params *sets, AVFrame *frame)
{
    FFViveAFGS1Sets s = { .sets = (AVFilmGrainAFGS1Params *)sets, .frame = frame };
    uint64_t status;
    return vive_afgs1_attach((uintptr_t)&s, sets->enable, (int64_t)AVERROR(ENOMEM), &status)
           ? (int)status : AVERROR_INVALIDDATA;
}

void ff_aom_uninit_film_grain_params(AVFilmGrainAFGS1Params *sets)
{
    FFViveAFGS1Sets s = { .sets = sets };
    vive_afgs1_reset((uintptr_t)&s);
}

typedef struct FFViveAFGS1Image {
    AVFrame *dst;
    const AVFrame *src;
    const AVFilmGrainParams *params;
} FFViveAFGS1Image;

static FFViveAFGS1Image *afgs_image(uint64_t job)
{
    return (FFViveAFGS1Image *)(uintptr_t)job;
}

bool ff_vive_afgs1_plane_counts(uint64_t job, uint64_t *y, uint64_t *u, uint64_t *v)
{
    const AVFilmGrainAOMParams *a = &afgs_image(job)->params->codec.aom;
    *y = a->num_y_points; *u = a->num_uv_points[0]; *v = a->num_uv_points[1];
    return true;
}

bool ff_vive_afgs1_copy_plane(uint64_t job, uint64_t plane, uint64_t width, uint64_t height)
{
    FFViveAFGS1Image *f = afgs_image(job);
    av_image_copy_plane(f->dst->data[plane], f->dst->linesize[plane],
                        f->src->data[plane], f->src->linesize[plane], width, height);
    return true;
}

bool ff_vive_afgs1_synth8(uint64_t job, uint64_t *status)
{
    FFViveAFGS1Image *f = afgs_image(job);
    *status = apply_film_grain_8(f->dst, f->src, f->params);
    return true;
}

bool ff_vive_afgs1_synth_high(uint64_t job, uint64_t depth, uint64_t *status)
{
    FFViveAFGS1Image *f = afgs_image(job);
    *status = apply_film_grain_16(f->dst, f->src, f->params, depth);
    return true;
}

int ff_aom_apply_film_grain(AVFrame *out, const AVFrame *in, const AVFilmGrainParams *params)
{
    FFViveAFGS1Image image = { out, in, params };
    const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(out->format);
    uint64_t depth, status;
    av_assert0(out->format == in->format);
    av_assert0(params->type == AV_FILM_GRAIN_PARAMS_AV1);
    uint32_t components[3][5];
    for (unsigned i = 0; i < 3; i++) {
        const AVComponentDescriptor *c = &d->comp[i];
        components[i][0] = c->plane;
        components[i][1] = c->step;
        components[i][2] = c->offset;
        components[i][3] = c->shift;
        components[i][4] = c->depth;
    }
    if (!vive_afgs1_format((const uint8_t *)components, sizeof(components), d->nb_components, d->flags,
                           d->log2_chroma_w, d->log2_chroma_h, HAVE_BIGENDIAN, &depth) ||
        !vive_afgs1_apply((uintptr_t)&image, out->width, out->height, d->log2_chroma_w,
                          d->log2_chroma_h, d->comp[0].step, depth, (int64_t)AVERROR_INVALIDDATA, &status))
        return AVERROR_INVALIDDATA;
    return (int)status;
}
