/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include "libavutil/film_grain_params.h"
#include "libavutil/frame.h"
#include "libavutil/mem.h"
#include "libavutil/pixdesc.h"

static uint32_t state = 5197;
static unsigned pick(unsigned n)
{
    state = state * UINT32_C(1664525) + UINT32_C(1013904223);
    return (state >> 12) % n;
}

static int selected(AVFrame *f)
{
    const AVFilmGrainParams *best = av_film_grain_params_select(f);
    if (!best) return -1;
    for (int i = 0; i < f->nb_side_data; i++)
        if ((const void *)best == f->side_data[i]->data) return i;
    return -2;
}

int main(void)
{
    AVFrame *f = av_frame_alloc();
    f->width = 640; f->height = 368;
    f->format = AV_PIX_FMT_YUV420P10;
    printf("empty %d\n", selected(f));
    av_frame_new_side_data(f, AV_FRAME_DATA_AFD, 1);
    AVFilmGrainParams *p[5];
    for (unsigned i = 0; i < 5; i++) p[i] = av_film_grain_params_create_side_data(f);
    printf("defaults %d %d %d %d %d\n", p[0]->type, p[0]->color_range, p[0]->color_primaries,
           p[0]->color_trc, p[0]->color_space);
    const int width[] = {0, 300, 400, 640, 641, -1}, height[] = {0, 100, 220, 368, 369, -1};
    const enum AVPixelFormat formats[] = { AV_PIX_FMT_NONE, AV_PIX_FMT_YUV420P, AV_PIX_FMT_YUV420P10,
        AV_PIX_FMT_YUV444P, AV_PIX_FMT_YUV422P12, AV_PIX_FMT_GRAY8, AV_PIX_FMT_RGB24 };
    for (unsigned test = 0; test < 2500; test++) {
        f->format = formats[pick(7)];
        f->color_primaries = pick(3) ? AVCOL_PRI_BT2020 : AVCOL_PRI_UNSPECIFIED;
        f->color_trc = pick(3) ? AVCOL_TRC_SMPTE2084 : AVCOL_TRC_UNSPECIFIED;
        f->colorspace = pick(3) ? AVCOL_SPC_BT2020_NCL : AVCOL_SPC_UNSPECIFIED;
        f->color_range = pick(3) ? AVCOL_RANGE_MPEG : AVCOL_RANGE_UNSPECIFIED;
        for (unsigned i = 0; i < 5; i++) {
            p[i]->type = pick(4);
            p[i]->width = width[pick(6)]; p[i]->height = height[pick(6)];
            p[i]->subsampling_x = (int)pick(4)-1; p[i]->subsampling_y = (int)pick(4)-1;
            p[i]->bit_depth_luma = pick(3) ? 0 : 8 + pick(5);
            p[i]->bit_depth_chroma = pick(3) ? 0 : 8 + pick(5);
            p[i]->color_primaries = pick(2) ? AVCOL_PRI_UNSPECIFIED : pick(2) ? AVCOL_PRI_BT709 : AVCOL_PRI_BT2020;
            p[i]->color_trc = pick(2) ? AVCOL_TRC_UNSPECIFIED : pick(2) ? AVCOL_TRC_BT709 : AVCOL_TRC_SMPTE2084;
            p[i]->color_range = pick(2) ? AVCOL_RANGE_UNSPECIFIED : pick(2) ? AVCOL_RANGE_MPEG : AVCOL_RANGE_JPEG;
            p[i]->color_space = pick(2) ? AVCOL_SPC_UNSPECIFIED : pick(2) ? AVCOL_SPC_BT709 : AVCOL_SPC_BT2020_NCL;
        }
        printf("order %u %d\n", test, selected(f));
    }
    f->format = AV_PIX_FMT_YUV444P;
    for (int i = 0; i < 5; i++) {
        *p[i] = (AVFilmGrainParams){ .type = AV_FILM_GRAIN_PARAMS_H274, .color_primaries = AVCOL_PRI_UNSPECIFIED,
            .color_trc = AVCOL_TRC_UNSPECIFIED, .color_space = AVCOL_SPC_UNSPECIFIED };
        p[i]->width = i % 2 ? 200 : 400; p[i]->height = i % 2 ? 300 : 100;
    }
    printf("crossing %d\n", selected(f));
    size_t size = 42;
    av_max_alloc(0);
    AVFilmGrainParams *refused = av_film_grain_params_alloc(&size);
    AVFilmGrainParams *side = av_film_grain_params_create_side_data(f);
    av_max_alloc(SIZE_MAX);
    printf("allocation %d %zu %d %d\n", !refused, size, !side, f->nb_side_data);
    av_frame_free(&f);
    return 0;
}
