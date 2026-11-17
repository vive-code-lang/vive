/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavcodec/aom_film_grain.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/pixdesc.h"

int ff_reference_aom_apply(AVFrame *, const AVFrame *, const AVFilmGrainParams *);

static unsigned next(unsigned *s)
{
    *s = *s * 1664525U + 1013904223U;
    return *s >> 8;
}

static void points(uint8_t p[][2], int n, unsigned *s)
{
    /* Pick one x in each bin. Endpoints, slopes and extrapolation vary by seed. */
    for (int i = 0; i < n; i++) {
        int low = i * 256 / n, range = (i + 1) * 256 / n - low;
        p[i][0] = low + next(s) % range;
        p[i][1] = next(s);
    }
}

static void model(AVFilmGrainParams *p, const AVPixFmtDescriptor *d, unsigned n, unsigned seed)
{
    AVFilmGrainAOMParams *a = &p->codec.aom;
    unsigned s = seed;
    p->type = AV_FILM_GRAIN_PARAMS_AV1;
    p->seed = next(&s) & 65535;
    p->bit_depth_luma = p->bit_depth_chroma = d->comp[0].depth;
    p->subsampling_x = d->log2_chroma_w;
    p->subsampling_y = d->log2_chroma_h;
    unsigned mask = 1 + n % 7;
    if (d->nb_components == 1) mask = 1;
    a->num_y_points = mask & 1 ? 1 + next(&s) % 14 : 0;
    points(a->y_points, a->num_y_points, &s);
    a->chroma_scaling_from_luma = d->nb_components > 1 && a->num_y_points && n % 3 == 0;
    for (int c = 0; c < 2; c++) {
        a->num_uv_points[c] = (mask & (2 << c)) && !a->chroma_scaling_from_luma ? 1 + next(&s) % 10 : 0;
        points(a->uv_points[c], a->num_uv_points[c], &s);
        a->uv_mult[c] = (next(&s) & 255) - 128;
        a->uv_mult_luma[c] = (next(&s) & 255) - 128;
        a->uv_offset[c] = (next(&s) & 511) - 256;
        for (int j = 0; j < 25; j++) a->ar_coeffs_uv[c][j] = (next(&s) & 255) - 128;
    }
    for (int j = 0; j < 24; j++) a->ar_coeffs_y[j] = (next(&s) & 255) - 128;
    a->ar_coeff_lag = n & 3;
    a->scaling_shift = 8 + next(&s) % 4;
    a->ar_coeff_shift = 6 + next(&s) % 4;
    a->grain_scale_shift = next(&s) % 4;
    a->overlap_flag = !!(n & 4);
    a->limit_output_range = !!(n & 2);
}

static AVFrame *image(enum AVPixelFormat fmt, int w, int h, int negative, int extra, unsigned seed)
{
    const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(fmt);
    AVFrame *f = av_frame_alloc();
    const int step = d->comp[0].step, distance = 256 * (h + 4);
    f->width = w; f->height = h; f->format = fmt;
    f->colorspace = seed & 1 ? AVCOL_SPC_RGB : AVCOL_SPC_BT709;
    for (int c = 0; c < d->nb_components; c++) {
        int width = AV_CEIL_RSHIFT(w, c ? d->log2_chroma_w : 0);
        int stride = ((width * step + 31) & ~31) + extra;
        unsigned s = seed + c;
        f->buf[c] = av_buffer_alloc(2 * distance);
        if (!f->buf[c]) return NULL;
        /* Bias both row directions into storage. Stock's row kernels reuse one
         * stride on two views. Even opposite-stride probes keep those reads live. */
        f->data[c] = f->buf[c]->data + distance;
        f->linesize[c] = negative ? -stride : stride;
        for (size_t i = 0; i < f->buf[c]->size; i += step) {
            unsigned value = next(&s) & ((1u << d->comp[0].depth) - 1);
            if (step == 1) f->buf[c]->data[i] = value;
            else AV_WN16(f->buf[c]->data + i, value);
        }
    }
    return f;
}

static int same(const AVFrame *a, const AVFrame *b, const char *what, const char *name, unsigned shape)
{
    for (int c = 0; c < AV_NUM_DATA_POINTERS && a->buf[c]; c++) {
        const AVBufferRef *aa = a->buf[c], *bb = b->buf[c];
        if (memcmp(aa->data, bb->data, aa->size)) {
            size_t i = 0;
            while (aa->data[i] == bb->data[i]) i++;
            fprintf(stderr, "%s shape %u %s plane %d at byte %zu: %u / %u\n",
                    name, shape, what, c, i, aa->data[i], bb->data[i]);
            return 0;
        }
    }
    return 1;
}

/* With all curves disabled no samples are modified. Every descriptor can
 * enter the real dispatcher, including software-ineligible and hardware types. */
static int compare_layouts(void)
{
    const AVPixFmtDescriptor *d = NULL;
    AVFilmGrainParams grain = { .type = AV_FILM_GRAIN_PARAMS_AV1 };
    uint8_t planes[3][64] = {{0}};
    AVFrame in = {.width = 1, .height = 1}, out = {.width = 1, .height = 1};
    int count = 0;
    for (int i = 0; i < 3; i++) {
        in.data[i] = planes[i];
        out.data[i] = planes[i] + 32;
        in.linesize[i] = out.linesize[i] = 32;
    }
    while ((d = av_pix_fmt_desc_next(d))) {
        in.format = out.format = av_pix_fmt_desc_get_id(d);
        if (ff_reference_aom_apply(&out, &in, &grain) != ff_aom_apply_film_grain(&out, &in, &grain)) {
            fprintf(stderr, "format dispatch differs for %s\n", d->name);
            return -1;
        }
        count++;
    }
    return count;
}

int main(void)
{
    static const enum AVPixelFormat formats[] = {
        AV_PIX_FMT_GRAY8, AV_PIX_FMT_YUV420P, AV_PIX_FMT_YUV422P, AV_PIX_FMT_YUV444P,
        AV_PIX_FMT_YUVJ420P, AV_PIX_FMT_YUVJ422P, AV_PIX_FMT_YUVJ444P,
#define HIGH(d) AV_PIX_FMT_GRAY ## d, AV_PIX_FMT_YUV420P ## d, AV_PIX_FMT_YUV422P ## d, AV_PIX_FMT_YUV444P ## d
        HIGH(9), HIGH(10), HIGH(12)
#undef HIGH
    };
    static const int shapes[][2] = {{1,1}, {2,2}, {31,31}, {32,32}, {33,33}, {31,33},
                                    {33,31}, {63,65}, {65,63}, {1,65}, {64,1}, {67,35}};
    unsigned calls = 0;
    for (unsigned f = 0; f < sizeof(formats) / sizeof(formats[0]); f++) {
        const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(formats[f]);
        for (unsigned shape = 0; shape < sizeof(shapes) / sizeof(shapes[0]); shape++) {
            unsigned index = f * 12 + shape, seed = 0x90abcdf3u + 163 * index;
            const int w = shapes[shape][0], h = shapes[shape][1];
            AVFilmGrainParams params = { .width=w, .height=h };
            AVFrame *src[2], *out[2];
            int status[2];
            model(&params, d, index, seed);
            for (int i = 0; i < 2; i++) {
                src[i] = image(formats[f], w, h, index & 1, 8, seed);
                out[i] = image(formats[f], w, h, index & 2, (index & 4) ? 16 : 8, seed + 32);
                if (!src[i] || !out[i]) return 2;
            }
            status[0] = ff_reference_aom_apply(out[0], src[0], &params);
            status[1] = ff_aom_apply_film_grain(out[1], src[1], &params);
            if (status[0] || status[1] || !same(src[0], src[1], "source", d->name, shape) ||
                !same(out[0], out[1], "output", d->name, shape)) return 1;
            for (int i = 0; i < 2; i++) { av_frame_free(&src[i]); av_frame_free(&out[i]); }
            calls++;
        }
    }
    int layouts = compare_layouts();
    if (layouts < 0) return 1;
    printf("%u complete frames and backing allocations, %d pixel format dispatches matched\n", calls, layouts);
    return 0;
}
