/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include "libavcodec/aom_film_grain.h"
#include "libavcodec/avcodec.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/pixdesc.h"

static void hex(const void *data, size_t count)
{
    static const char digits[] = "0123456789abcdef";
    const uint8_t *p = data;
    for (size_t i = 0; i < count; i++) {
        putchar(digits[p[i] >> 4]);
        putchar(digits[p[i] & 15]);
    }
}

static void params(const AVBufferRef *buf)
{
    if (!buf) { printf(" -"); return; }
    const AVFilmGrainParams *p = (const void *)buf->data;
    const AVFilmGrainAOMParams *a = &p->codec.aom;
    printf(" %zu,%d,%"PRIu64, buf->size, av_buffer_get_ref_count(buf), p->seed);
    const int fields[] = {p->type, p->width, p->height, p->subsampling_x, p->subsampling_y,
        p->color_range, p->color_primaries, p->color_trc, p->color_space,
        p->bit_depth_luma, p->bit_depth_chroma, a->num_y_points, a->chroma_scaling_from_luma,
        a->num_uv_points[0], a->num_uv_points[1], a->scaling_shift, a->ar_coeff_lag,
        a->ar_coeff_shift, a->grain_scale_shift, a->uv_mult[0], a->uv_mult[1],
        a->uv_mult_luma[0], a->uv_mult_luma[1], a->uv_offset[0], a->uv_offset[1],
        a->overlap_flag, a->limit_output_range};
    for (size_t i = 0; i < FF_ARRAY_ELEMS(fields); i++)
        printf(",%d", fields[i]);
#define ARRAY(name) putchar(':'); hex(a->name, sizeof(a->name))
    ARRAY(y_points); ARRAY(uv_points); ARRAY(ar_coeffs_y); ARRAY(ar_coeffs_uv);
#undef ARRAY
}

static const enum AVPixelFormat formats[] = { AV_PIX_FMT_GRAY8, AV_PIX_FMT_GRAY9,
    AV_PIX_FMT_GRAY10, AV_PIX_FMT_GRAY12, AV_PIX_FMT_YUV420P, AV_PIX_FMT_YUVJ420P,
    AV_PIX_FMT_YUV422P, AV_PIX_FMT_YUVJ422P, AV_PIX_FMT_YUV444P, AV_PIX_FMT_YUVJ444P,
    AV_PIX_FMT_YUV420P9, AV_PIX_FMT_YUV422P9, AV_PIX_FMT_YUV444P9, AV_PIX_FMT_YUV420P10,
    AV_PIX_FMT_YUV422P10, AV_PIX_FMT_YUV444P10, AV_PIX_FMT_YUV420P12,
    AV_PIX_FMT_YUV422P12, AV_PIX_FMT_YUV444P12, AV_PIX_FMT_YUV444P16 };

static int image(const AVFilmGrainParams *p, unsigned format)
{
    AVFrame *in = av_frame_alloc(), *out = av_frame_alloc();
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(formats[format]);
    const int depth = desc->comp[0].depth, step = desc->comp[0].step;
    int changed = 0;
    in->width = out->width = 37;
    in->height = out->height = 35;
    in->format = out->format = formats[format];
    if (av_frame_get_buffer(in, 32) < 0 || av_frame_get_buffer(out, 32) < 0)
        exit(2);
    for (int i = 0; i < desc->nb_components; i++) {
        int w = AV_CEIL_RSHIFT(in->width, i ? desc->log2_chroma_w : 0);
        int h = AV_CEIL_RSHIFT(in->height, i ? desc->log2_chroma_h : 0);
        for (int y = 0; y < h; y++) {
            uint8_t *src = in->data[i] + y*in->linesize[i];
            memset(src, 0, in->linesize[i]);
            memset(out->data[i] + y*out->linesize[i], 0xa5, out->linesize[i]);
            for (int x = 0; x < w; x++) {
                unsigned v = ((3*x + 21*y + 19*i) & 255) << (depth - 8);
                if (step == 1) src[x] = v;
                else AV_WN16(src + 2*x, v);
            }
        }
    }
    int ret = ff_aom_apply_film_grain(out, in, p);
    printf(" pixels:");
    for (int i = 0; i < desc->nb_components; i++) {
        int w = AV_CEIL_RSHIFT(in->width, i ? desc->log2_chroma_w : 0) * step;
        int h = AV_CEIL_RSHIFT(in->height, i ? desc->log2_chroma_h : 0);
        for (int y = 0; y < h; y++) {
            const uint8_t *row = out->data[i] + y*out->linesize[i];
            changed |= !!memcmp(row, in->data[i] + y*in->linesize[i], w);
            hex(row, w);
        }
    }
    printf(" changed:%d", changed);
    av_frame_free(&in);
    av_frame_free(&out);
    return ret;
}

int main(void)
{
    AVFilmGrainAFGS1Params s = {0};
    AVFrame *frame = av_frame_alloc();
    uint8_t header[12];
    while (fread(header, 1, sizeof(header), stdin) == sizeof(header)) {
        unsigned size = AV_RB32(header+8);
        int limit = (int32_t)AV_RB32(header+4), ret = 0;
        uint8_t *payload = av_mallocz((size_t)size + AV_INPUT_BUFFER_PADDING_SIZE);
        if (!payload || fread(payload, 1, size, stdin) != size) return 2;
        printf("%c", header[0]);
        if (limit >= 0) av_max_alloc(limit);
        switch (header[0]) {
        case 'P': ret = ff_aom_parse_film_grain_sets(&s, payload, size); break;
        case 'N': ret = ff_aom_parse_film_grain_sets(&s, payload, -1); break;
        case 'A': ret = ff_aom_attach_film_grain_sets(&s, frame); break;
        case 'U': ff_aom_uninit_film_grain_params(&s); break;
        case 'F': av_frame_unref(frame); break;
        case 'G':
            if (!s.sets[header[2]] || header[1] >= FF_ARRAY_ELEMS(formats)) return 2;
            ret = image((const void *)s.sets[header[2]]->data, header[1]); break;
        default: return 2;
        }
        av_max_alloc(SIZE_MAX);
        unsigned mask = 0;
        for (unsigned i = 0; i < FF_ARRAY_ELEMS(s.sets); i++)
            mask |= !!s.sets[i] << i;
        printf(" ret:%d enabled:%d mask:%02x refs:%d", ret, s.enable, mask, frame->nb_side_data);
        for (unsigned i = 0; i < FF_ARRAY_ELEMS(s.sets); i++) params(s.sets[i]);
        for (int i = 0; i < frame->nb_side_data; i++) {
            const AVFrameSideData *sd = frame->side_data[i];
            printf(" frame:%d", sd->type);
            params(sd->buf);
        }
        putchar('\n');
        av_free(payload);
    }
    ff_aom_uninit_film_grain_params(&s);
    av_frame_free(&frame);
    return ferror(stdin) || ferror(stdout);
}
