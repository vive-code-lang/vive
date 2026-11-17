/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_film_grain.h>

bool ff_vive_grain_frame(uint64_t job, uint64_t *count, uint64_t *w, uint64_t *h, uint64_t *depth,
                         uint64_t *sx, uint64_t *sy, uint64_t *range, uint64_t *primaries,
                         uint64_t *trc, uint64_t *space)
{
    const AVFrame *f = (const AVFrame *)(uintptr_t)job;
    const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(f->format);
    if (!d)
        return false;
    *count = f->nb_side_data;
    *w = f->width;
    *h = f->height;
    *depth = d->comp[0].depth;
    *sx = d->log2_chroma_w;
    *sy = d->log2_chroma_h;
    *range = f->color_range;
    *primaries = f->color_primaries;
    *trc = f->color_trc;
    *space = f->colorspace;
    return true;
}

bool ff_vive_grain_entry(uint64_t job, uint64_t i, uint64_t *type, uint64_t *w, uint64_t *h,
                         uint64_t *luma, uint64_t *chroma, uint64_t *sx, uint64_t *sy,
                         uint64_t *range, uint64_t *primaries, uint64_t *trc, uint64_t *space)
{
    const AVFrameSideData *sd = ((const AVFrame *)(uintptr_t)job)->side_data[i];
    if (sd->type != AV_FRAME_DATA_FILM_GRAIN_PARAMS)
        return false;
    const AVFilmGrainParams *p = (const AVFilmGrainParams *)sd->data;
    *type = p->type;
    *w = p->width;
    *h = p->height;
    *luma = p->bit_depth_luma;
    *chroma = p->bit_depth_chroma;
    *sx = p->subsampling_x;
    *sy = p->subsampling_y;
    *range = p->color_range;
    *primaries = p->color_primaries;
    *trc = p->color_trc;
    *space = p->color_space;
    return true;
}

AVFilmGrainParams *av_film_grain_params_create_side_data(AVFrame *frame)
{
    AVFrameSideData *sd = av_frame_new_side_data(frame, AV_FRAME_DATA_FILM_GRAIN_PARAMS,
                                                 sizeof(AVFilmGrainParams));
    if (!sd)
        return NULL;
    vive_film_grain_defaults(sd->data, sd->size, offsetof(AVFilmGrainParams, color_primaries),
                             offsetof(AVFilmGrainParams, color_trc), offsetof(AVFilmGrainParams, color_space),
                             HAVE_BIGENDIAN);
    return (AVFilmGrainParams *)sd->data;
}

const AVFilmGrainParams *av_film_grain_params_select(const AVFrame *f)
{
    uint64_t index;
    vive_film_grain_select((uintptr_t)f, &index);
    return index == UINT64_MAX ? NULL : (const AVFilmGrainParams *)f->side_data[index]->data;
}
