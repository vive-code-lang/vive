/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Build in the decoder's translation unit so stock and Surface expose identical
 * private Frame state to this independent input generator. */
#define HAVE_AV_CONFIG_H 1
#include <stdio.h>
#include "libavcodec/av1dec.c"

static uint32_t seed = 0x41e5b995;
static uint32_t word(void)
{
    seed = 1664525 * seed + 1013904223;
    return seed ^ (seed >> 17);
}

#define DUMP(c) fwrite(&(c), sizeof(c), 1, stdout)

static void frame(unsigned n)
{
    AV1DecContext s = {0};
    AV1RawSequenceHeader seq = {0};
    AV1RawFrameHeader h = {0}, past[AV1_NUM_REF_FRAMES] = {{0}};
    AV1Frame *f = &s.cur_frame;
    s.raw_seq = &seq;
    s.raw_frame_header = &h;
    seq.enable_order_hint = n % 11 != 0;
    seq.order_hint_bits_minus_1 = n % 8;
    unsigned mask = (2 << seq.order_hint_bits_minus_1) - 1;
    h.order_hint = word() & mask;
    h.frame_type = (n % 8 < 5) ? AV1_FRAME_INTER : n % 4;
    h.reference_select = n % 13 != 0;
    h.primary_ref_frame = word() % 8;
    h.allow_high_precision_mv = word() & 1;
    h.force_integer_mv = word() & 1;
    h.base_q_idx = (n & 4) ? word() & 255 : 0;
    if (n % 11 == 0) h.delta_q_v_dc = -1;
    if (n % 19 == 0) h.delta_q_y_dc = 3;
    h.film_grain.apply_grain = n % 3 != 0;
    h.film_grain.update_grain = n % 2;
    h.film_grain.grain_seed = word();
    h.film_grain.film_grain_params_ref_idx = word() & 7;
    h.film_grain.num_y_points = 3;
    h.film_grain.point_y_scaling[0] = 93;
    f->skip_mode_frame_idx[0] = 13;
    f->skip_mode_frame_idx[1] = 14;
    for (int i = 0; i < AV1_NUM_REF_FRAMES; ++i) {
        AV1Frame *r = &s.ref[i];
        past[i].order_hint = word() & mask;
        if (n % 17 || i != n % 8) r->raw_frame_header = &past[i];
        r->order_hint = word() & mask;
        r->film_grain.grain_seed = word();
        r->film_grain.point_y_scaling[0] = word();
        h.feature_enabled[i][AV1_SEG_LVL_ALT_Q] = word() & 1;
        h.feature_value[i][AV1_SEG_LVL_ALT_Q] = (int)(word() % 511) - 255;
        f->gm_invalid[i] = word() & 1;
        for (int j = 1; j < AV1_NUM_REF_FRAMES; ++j) {
            for (int k = 0; k < 6; ++k) {
                int unit = k % 3 == 2 ? 65536 : 0;
                r->gm_params[j][k] = unit + ((int)(word() % 4097) - 2048) * (k < 2 ? 1024 : 2);
            }
        }
    }
    for (int i = 0; i < AV1_REFS_PER_FRAME; ++i) {
        int ref = i + AV1_REF_FRAME_LAST;
        h.ref_frame_idx[i] = word() % 8;
        int mode = word() % 4;
        h.is_global[ref] = mode != AV1_WARP_MODEL_IDENTITY;
        h.is_rot_zoom[ref] = mode == AV1_WARP_MODEL_ROTZOOM;
        h.is_translation[ref] = mode == AV1_WARP_MODEL_TRANSLATION;
        for (int k = 0; k < 6; ++k) {
            unsigned radius = k < 2 && h.is_translation[ref] ? 1 << (8+h.allow_high_precision_mv) : 4096;
            h.gm_params[ref][k] = word() % (2*radius+1);
        }
    }
#if defined(CONFIG_LIBVIVE_AV1_DECODER) && CONFIG_LIBVIVE_AV1_DECODER
    av1_derive_frame(&s);
#else
    global_motion_params(&s);
    skip_mode_params(&s);
    coded_lossless_param(&s);
    order_hint_info(&s);
    load_grain_params(&s);
    f->force_integer_mv = h.force_integer_mv || h.frame_type == AV1_FRAME_KEY || h.frame_type == AV1_FRAME_INTRA_ONLY;
#endif
    DUMP(f->gm_type); DUMP(f->gm_invalid); DUMP(f->gm_params); DUMP(f->skip_mode_frame_idx);
    DUMP(f->order_hint); DUMP(f->order_hints); DUMP(f->ref_frame_sign_bias); DUMP(f->coded_lossless);
    DUMP(f->force_integer_mv); DUMP(f->film_grain);
}

static void tiles(unsigned n)
{
    uint8_t data[512] = {0};
    TileGroupInfo out[16];
    AV1RawFrameHeader h = {0};
    AV1RawTileGroup g = {0};
    AV1DecContext s = {0};
    AVCodecContext codec = {0};
    unsigned pos = 0;
    s.raw_frame_header = &h;
    s.tile_group_info = out;
    codec.priv_data = &s;
    memset(out, 0xa5, sizeof(out));
    h.tile_cols = 1 + n % 4;
    h.tile_size_bytes_minus1 = (n / 4) % 4;
    g.tg_start = word() % 8;
    g.tg_end = g.tg_start + word() % 8;
    for (int i = g.tg_start; i < g.tg_end; ++i) {
        unsigned len = 1 + word() % 29;
        data[pos] = len-1;
        pos += h.tile_size_bytes_minus1+1;
        pos += len;
    }
    pos += word() % 20;
    if (n % 5 == 0 && pos) pos = word() % pos;
    if (n % 11 == 0 && pos) data[0] = UINT8_MAX;
    g.tile_data.data = data;
    g.tile_data.data_size = pos;
    int status = get_tiles_info(&codec, &g);
    DUMP(status); DUMP(s.tg_start); DUMP(s.tg_end); DUMP(out);
}

static int side_data(unsigned n)
{
    AVFrame *src = av_frame_alloc(), *out = av_frame_alloc();
    AVCodecContext *c = avcodec_alloc_context3(NULL);
    AV1RawMetadataHDRMDCV mastering = {0};
    AV1RawMetadataHDRCLL light = {0};
    AV1RawMetadataITUTT35 md = {0};
    static const uint8_t messages[][18] = {
        {0, 0x31, 'G','A','9','4', 3, 0x41, 0xff, 0xfd, 0x11, 0x12, 0xff},
        {0, 0x3b, 0, 0, 8, 0, 0xc0, 0xff, 0x01},
        {0, 0x3c, 0, 1, 4, 0xff, 0x00, 0x01, 0x80},
        {0, 0x3c, 0, 1, 5, 0xff},
    };
    const AVCodec *decoder = avcodec_find_decoder_by_name("av1");
    if (!src || !out || !c || !decoder || avcodec_open2(c, decoder, NULL) < 0) return 1;
    AV1DecContext *s = c->priv_data;
    src->width = 48; src->height = 32; src->format = AV_PIX_FMT_YUV420P;
    if (av_frame_get_buffer(src, 0) < 0) return 1;
    s->cur_frame.f = src;
    s->cur_frame.spatial_id = n % 3;
    s->operating_point_idc = n % 5 == 0 ? 0xf00 : 0;
    mastering.luminance_max = 999 + n;
    mastering.luminance_min = n;
    for (unsigned i = 0; i < 3; ++i) {
        mastering.primary_chromaticity_x[i] = word();
        mastering.primary_chromaticity_y[i] = word();
    }
    mastering.white_point_chromaticity_x = word(); mastering.white_point_chromaticity_y = word();
    light.max_cll = 3180; light.max_fall = 146;
    s->mdcv = n % 2 ? NULL : &mastering;
    s->cll = n % 3 ? &light : NULL;
    AV1RawFilmGrainParams *g = &s->cur_frame.film_grain;
    memset(g, n, sizeof(*g));
    g->apply_grain = n % 4 != 0; g->grain_seed = word();
    g->num_y_points = n % 15; g->num_cb_points = n % 11; g->num_cr_points = (n + 3) % 11;
    for (unsigned i = 0; i < sizeof(g->ar_coeffs_cr_plus_128); ++i) {
        if (i < sizeof(g->ar_coeffs_y_plus_128)) g->ar_coeffs_y_plus_128[i] = word();
        g->ar_coeffs_cb_plus_128[i] = word(); g->ar_coeffs_cr_plus_128[i] = word();
    }
    c->export_side_data = n % 7 ? AV_CODEC_EXPORT_DATA_FILM_GRAIN : 0;
    s->pkt->pts = 123 + n; s->pkt->dts = 119 + n;
    for (unsigned j = 0; j <= n % 3; ++j) {
        unsigned which = (n + j) % FF_ARRAY_ELEMS(messages);
        md.itu_t_t35_country_code = n % 8 ? 0xb5 : 0;
        md.payload_size = (n % 4) ? sizeof(messages[0]) : n % 9;
        md.payload_ref = av_buffer_alloc(md.payload_size + AV_INPUT_BUFFER_PADDING_SIZE);
        if (!md.payload_ref) return 1;
        md.payload = md.payload_ref->data;
        memcpy(md.payload, messages[which], md.payload_size);
        memset(md.payload + md.payload_size, 0, AV_INPUT_BUFFER_PADDING_SIZE);
        if (av_fifo_write(s->itut_t35_fifo, &md, 1) < 0) return 1;
    }
    int status = set_output_frame(c, out);
    DUMP(status); DUMP(out->pts); DUMP(out->pkt_dts); DUMP(out->nb_side_data);
    for (int i = 0; i < out->nb_side_data; ++i) {
        const AVFrameSideData *side = out->side_data[i];
        DUMP(side->type); DUMP(side->size); fwrite(side->data, 1, side->size, stdout);
    }
    s->cur_frame.f = NULL;
    s->mdcv = NULL; s->cll = NULL;
    avcodec_flush_buffers(c);
    av_frame_free(&src); av_frame_free(&out); avcodec_free_context(&c);
    return 0;
}

int main(void)
{
    for (unsigned i = 0; i < 4096; ++i) { frame(i); tiles(i); }
    av_log_set_level(AV_LOG_QUIET);
    for (unsigned i = 0; i < 128; ++i) if (side_data(i)) return 1;
    return ferror(stdout) != 0;
}
