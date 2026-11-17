/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "libavcodec/h2645_sei.h"
#include "libavutil/internal.h"
#include "libavutil/refstruct.h"
#include "libavutil/stereo3d.h"

enum { PACK = 1, ROT = 2, CAPTION = 4, AFD = 8, LCEVC = 16, GRAIN = 32, COMMON = 64 };
static unsigned calls;

static void word(uint64_t value)
{
    fwrite(&value, sizeof(value), 1, stdout);
}

static void side_data(const AVFrameSideData *sd)
{
    word(sd->type);
    if (sd->type == AV_FRAME_DATA_FILM_GRAIN_PARAMS) {
        const AVFilmGrainParams *g = (const void *)sd->data;
        const AVFilmGrainH274Params *h = &g->codec.h274;
        const int fields[] = {g->type, g->width, g->height, g->subsampling_x, g->subsampling_y,
                              g->color_range, g->color_primaries, g->color_trc, g->color_space,
                              g->bit_depth_luma, g->bit_depth_chroma, h->model_id,
                              h->blending_mode_id, h->log2_scale_factor};
        word(g->seed);
        fwrite(fields, sizeof(fields), 1, stdout);
#define WRITE_FIELD(f) fwrite(&h->f, sizeof(h->f), 1, stdout)
        WRITE_FIELD(component_model_present);
        WRITE_FIELD(num_intensity_intervals);
        WRITE_FIELD(num_model_values);
        WRITE_FIELD(intensity_interval_lower_bound);
        WRITE_FIELD(intensity_interval_upper_bound);
        WRITE_FIELD(comp_model_value);
#undef WRITE_FIELD
    } else if (sd->type == AV_FRAME_DATA_STEREO3D) {
        const AVStereo3D *s = (const void *)sd->data;
        word(s->type); word(s->flags); word(s->view);
    } else {
        word(sd->size);
        fwrite(sd->data, 1, sd->size, stdout);
    }
}

static AVBufferRef *payload(const char *text)
{
    AVBufferRef *buf = av_buffer_alloc(strlen(text));
    memcpy(buf->data, text, buf->size);
    return buf;
}

static void observe(AVCodecContext *ctx, unsigned mask, int kind, unsigned flags, int max_alloc)
{
    H2645SEI s = {0};
    H2645VUI vui = {
        .video_signal_type_present_flag = !!(flags & 1), .video_full_range_flag = !!(flags & 2),
        .colour_description_present_flag = !!(flags & 4),
        .colour_primaries = AVCOL_PRI_BT2020, .transfer_characteristics = AVCOL_TRC_SMPTE2084,
        .matrix_coeffs = AVCOL_SPC_BT2020_NCL,
    };
    if (mask & PACK) {
        s.frame_packing = (H2645SEIFramePacking) {
            .present = 1, .arrangement_type = kind, .quincunx_sampling_flag = flags & 1,
            .current_frame_is_frame0_flag = !!(flags & 2), .content_interpretation_type = (flags >> 2) & 3,
        };
    }
    if (mask & ROT)
        s.display_orientation = (H2645SEIDisplayOrientation) {
            .present = 1, .anticlockwise_rotation = kind, .hflip = flags & 1, .vflip = !!(flags & 2),
        };
    if (mask & CAPTION)
        s.a53_caption.buf_ref = payload("caption");
    if (mask & AFD)
        s.afd = (H2645SEIAFD) {.present = 1, .active_format_description = 10};
    if (mask & LCEVC)
        s.lcevc.info = payload("LCEVC");
    if (mask & GRAIN) {
        H2645SEIFilmGrainCharacteristics *f = av_refstruct_allocz(sizeof(*f));
        s.film_grain_characteristics = f;
        f->present = 1;
        f->separate_colour_description_present_flag = !!(flags & 8);
        f->bit_depth_luma = 11; f->bit_depth_chroma = 10;
        f->full_range = 1; f->color_primaries = 2; f->transfer_characteristics = 8;
        f->matrix_coeffs = 4; f->model_id = 1; f->blending_mode_id = 1; f->log2_scale_factor = 3;
        f->repetition_period = flags & 2; f->persistence_flag = flags & 1;
        for (int i = 0; i < 3; i++) {
            f->comp_model_present_flag[i] = 1;
            f->num_intensity_intervals[i] = 2;
            f->num_model_values[i] = 3;
            for (int j = 0; j < 2; j++) {
                f->intensity_interval_lower_bound[i][j] = 2 * j;
                f->intensity_interval_upper_bound[i][j] = 2 * j + 1;
                for (int k = 0; k < 3; k++)
                    f->comp_model_value[i][j][k] = 3 * i + 5 * j - 7 * k;
            }
        }
    }
    if (mask & COMMON)
        s.content_light = (H2645SEIContentLight){.present=1, .max_content_light_level=701,
                                                 .max_pic_average_light_level=229};
    /* Reuse decoder state on a second fresh frame to expose transfer and persistence. */
    for (int i = 0; i < 2; i++) {
        AVFrame *frame = av_frame_alloc();
        frame->width = 132; frame->height = 77;
#if FF_API_CODEC_PROPS
FF_DISABLE_DEPRECATION_WARNINGS
        ctx->properties = 0;
FF_ENABLE_DEPRECATION_WARNINGS
#endif
        av_max_alloc(max_alloc);
        int ret = ff_h2645_sei_to_frame(frame, &s, ctx->codec_id, ctx, &vui, 9, 8, i ? -3 : 17);
        av_max_alloc(INT_MAX);
        word(calls++); word(ret); word(!!s.a53_caption.buf_ref); word(!!s.lcevc.info);
        word(s.afd.present); word(s.film_grain_characteristics ? s.film_grain_characteristics->present : 0);
#if FF_API_CODEC_PROPS
FF_DISABLE_DEPRECATION_WARNINGS
        word(ctx->properties);
FF_ENABLE_DEPRECATION_WARNINGS
#endif
        word(frame->nb_side_data);
        for (int j = 0; j < frame->nb_side_data; j++)
            side_data(frame->side_data[j]);
        av_frame_free(&frame);
    }
    ff_h2645_sei_reset(&s);
}

int main(void)
{
    const enum AVCodecID codecs[] = { AV_CODEC_ID_H264, AV_CODEC_ID_HEVC, AV_CODEC_ID_VVC };
    const unsigned masks[] = { PACK, ROT, CAPTION, AFD, LCEVC, GRAIN, COMMON, 127 };
    const int limits[] = { 1, 16, 64, 256, 4096, INT_MAX };
    av_log_set_level(AV_LOG_QUIET);
    for (int i = 0; i < 3; i++) {
        const AVCodec *codec = avcodec_find_decoder(codecs[i]);
        AVCodecContext *ctx;
        if (!codec)
            continue;
        ctx = avcodec_alloc_context3(codec);
        ctx->thread_count = 1;
        if (avcodec_open2(ctx, codec, NULL) < 0)
            return 2;
        for (int kind = -1; kind <= 7; kind++)
            for (int flags = 0; flags < 16; flags++)
                observe(ctx, PACK, kind, flags, INT_MAX);
        for (int angle = 0; angle <= 65535; angle += 13107)
            for (int flags = 0; flags < 4; flags++)
                observe(ctx, ROT, angle, flags, INT_MAX);
        for (int flags = 0; flags < 16; flags++)
            observe(ctx, GRAIN | COMMON, 0, flags, INT_MAX);
        for (unsigned m = 0; m < sizeof(masks)/sizeof(masks[0]); m++)
            for (unsigned j = 0; j < sizeof(limits)/sizeof(limits[0]); j++)
                observe(ctx, masks[m], 3, 5, limits[j]);
        avcodec_free_context(&ctx);
    }
    fprintf(stderr, "%u frame transfers\n", calls);
    return ferror(stdout);
}
