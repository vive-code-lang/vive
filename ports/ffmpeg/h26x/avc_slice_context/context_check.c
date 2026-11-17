/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Exercise the private lifecycle using initialized libavcodec contexts. */
#include "config.h"
#include "libavutil/internal.h"
#define h264_slice_header_init stock_header
#define h264_init_ps stock_parameters
#define get_pixel_format stock_pixel
#define init_dimensions stock_dimensions
#include "libavcodec/h264_slice.c"
#undef h264_slice_header_init
#undef h264_init_ps
#undef get_pixel_format
#undef init_dimensions
#include <avc_slice_context_adapter.h>
#include <stdio.h>

static enum AVPixelFormat get_pixel_format(H264Context *h, int force)
{
    return avc_decoder_pixel_format(h, force);
}

static int negotiations;

static enum AVPixelFormat pick_software(AVCodecContext *c, const enum AVPixelFormat *formats)
{
    negotiations++;
    while (formats[1] != AV_PIX_FMT_NONE)
        formats++;
    return *formats;
}

typedef struct Observation {
    int fields[64];
    int offsets[4];
    uint8_t hist[2][2][5 * 8];
    H264DSPContext dsp;
} Observation;

static Observation run(unsigned k, int checked, int parameters)
{
    const AVCodec *codec = avcodec_find_decoder(AV_CODEC_ID_H264);
    AVCodecContext *c = avcodec_alloc_context3(codec);
    int result;
    c->width = 64;
    c->height = 48;
    c->thread_type = FF_THREAD_SLICE;
    c->thread_count = (k & 1) ? 2 : 1;
    c->get_format = pick_software;
    if (avcodec_open2(c, codec, NULL) < 0)
        abort();
    H264Context *h = c->priv_data;
    SPS s = {0}, next;
    PPS *pps = av_refstruct_allocz(sizeof(*pps));
    if (!pps)
        abort();
    h->ps.pps_list[0] = pps;
    h->ps.pps = av_refstruct_ref(pps);
    pps->sps = &s;
    h->ps.sps = &s;
    h->width = 64;
    h->height = 48;
    h->mb_width = s.mb_width = 4;
    h->mb_height = s.mb_height = 3;
    h->mb_num = 12;
    h->mb_stride = 5;
    h->b_stride = 16;
    h->x264_build = (int[]){ -1, 0, 43, 44, 170 }[k % 5];
    s.bit_depth_luma = s.bit_depth_chroma = (int[]){8, 9, 10, 12, 14, 11}[(k / 3) % 6];
    s.chroma_format_idc = k / 5 % 4;
    s.transform_bypass = k % 2;
    s.timing_info_present_flag = k % 4 != 0;
    s.num_units_in_tick = (uint32_t[]){0, 1001, 0x80000001U, 0xffffffffU}[k % 4];
    s.time_scale = (uint32_t[]){0, 48000, 60000, 0x80000000U}[k / 4 % 4];
    s.vui.sar = (AVRational){1 + (int)k % 3, 2};
    s.vui.video_signal_type_present_flag = k & 1;
    s.vui.video_full_range_flag = k >> 1 & 1;
    s.vui.colour_description_present_flag = k % 3 != 0;
    s.vui.matrix_coeffs = k % 5;
    s.vui.colour_primaries = 9;
    s.vui.transfer_characteristics = 16;
    s.vui.chroma_location = k % 7;
    h->sei.common.alternative_transfer.present = k % 4 != 0;
    h->sei.common.alternative_transfer.preferred_transfer_characteristics = (int[]){1,2,16,255}[k % 4];
    c->pix_fmt = AV_PIX_FMT_YUV420P;
    negotiations = 0;
    if (parameters) {
        H264SliceContext *worker = h->slice_ctx;
        result = checked ? h264_init_ps(h, worker, 1) : stock_parameters(h, worker, 1);
        if (result == 0) {
            next = s;
            if (k & 2) {
                next.mb_width += (k >> 3) & 1;
                next.vui.sar.num += (k >> 2) & 1;
                next.vui.matrix_coeffs += (k >> 4) & 1;
                pps->sps = &next;
            }
            h->setup_finished = !!(k & 32);
            if (k & 8 && h->nb_slice_ctx > 1)
                worker++;
            result = checked ? h264_init_ps(h, worker, 1) : stock_parameters(h, worker, 1);
        }
    } else {
        if (k % 17 == 0)
            h->ps.sps = NULL;
        if (k % 7 == 0)
            av_max_alloc(16);
        else if (k % 11 == 0)
            av_max_alloc(200);
        result = checked ? h264_slice_header_init(h) : stock_header(h);
        av_max_alloc(SIZE_MAX);
    }
    Observation o = { .fields = {
        result, negotiations, h->context_initialized, h->nb_slice_ctx, h->first_field, h->prev_interlaced_frame,
        c->framerate.num, c->framerate.den, c->sample_aspect_ratio.num, c->sample_aspect_ratio.den,
        c->width, c->height, c->coded_width, c->coded_height, c->profile, c->level, c->refs, c->pix_fmt,
        c->color_range, c->color_primaries, c->colorspace, c->color_trc, c->chroma_sample_location,
        h->crop_left, h->crop_right, h->crop_top, h->crop_bottom, h->mb_width, h->mb_height,
        h->mb_num, h->mb_stride, h->b_stride, h->cur_bit_depth_luma, h->pixel_shift,
        h->bit_depth_luma, c->bits_per_raw_sample, h->chroma_format_idc, h->cur_chroma_format_idc,
        h->chroma_x_shift, h->chroma_y_shift, h->er.mb_width, h->er.mb_height,
        h->intra4x4_pred_mode != NULL, h->slice_table != NULL, h->ps.sps == &s, h->ps.sps == &next,
        h->next_outputed_poc, h->mmco_reset, h->poc.prev_frame_num }};
    for (int i = 0; i < h->nb_slice_ctx; i++) {
        H264SliceContext *sl = &h->slice_ctx[i];
        o.offsets[i * 2] = h->intra4x4_pred_mode ? sl->intra4x4_pred_mode - h->intra4x4_pred_mode : -1;
        o.offsets[i * 2+1] = h->mvd_table[0] ? sl->mvd_table[0] - h->mvd_table[0] : -1;
        memcpy(o.hist[i], sl->ref_cache, sizeof(o.hist[i]));
    }
    o.dsp = h->h264dsp;
    avcodec_free_context(&c);
    return o;
}

int main(void)
{
    av_log_set_level(AV_LOG_QUIET);
    for (int stage = 0; stage < 2; stage++)
        for (unsigned i = 0; i < 384; i++) {
            Observation stock = run(i, 0, stage);
            Observation candidate = run(i, 1, stage);
            if (memcmp(&stock, &candidate, sizeof(stock))) {
                fprintf(stderr, "context mismatch stage %d case %u\n", stage, i);
                for (size_t j = 0; j < FF_ARRAY_ELEMS(stock.fields); j++)
                    if (stock.fields[j] != candidate.fields[j])
                        fprintf(stderr, "field[%zu] %d != %d\n", j, stock.fields[j], candidate.fields[j]);
                return 1;
            }
        }
    puts("384 header init and 384 parameter-set/reinit histories matched");
}
