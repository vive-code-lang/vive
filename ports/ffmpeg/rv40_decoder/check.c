/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define rv40_init_tables stock_tables
#define rv40_parse_slice_header stock_slice
#define rv40_decode_intra_types stock_intra
#define rv40_decode_mb_info stock_mb
#define rv40_loop_filter stock_filter
#include "stock_rv40.h"
#undef rv40_init_tables
#undef rv40_parse_slice_header
#undef rv40_decode_intra_types
#undef rv40_decode_mb_info
#undef rv40_loop_filter
#include "rv40_decoder_adapter.h"

static uint32_t rng(void)
{
    static uint32_t s = 41379;
    s = s * 1664525U + 1013904223U;
    return s;
}

static void put(uint8_t *data, unsigned *at, unsigned count, unsigned value)
{
    while (count--) {
        data[*at / 8] |= (value >> count & 1) << (7 - *at % 8);
        ++*at;
    }
}

static int same_reader(const GetBitContext *a, const GetBitContext *b)
{
    uint8_t left[24] = { 0 }, right[24] = { 0 };
    vive_ff_load_bits(left, a);
    vive_ff_load_bits(right, b);
    return !memcmp(left, right, sizeof(left));
}

static int tables(void)
{
    stock_tables();
    rv40_init_tables();
    if (memcmp(aic_top_vlc, rv40_cells, sizeof(rv40_cells))) {
        for (size_t i = 0; i < FF_ARRAY_ELEMS(aic_top_vlc); ++i)
            if (memcmp(aic_top_vlc + i, rv40_cells + 4*i, 4)) {
                fprintf(stderr, "canonical VLC cell %zu: expected %d/%d, got %d/%d\n", i,
                        aic_top_vlc[i].sym, aic_top_vlc[i].len, (int16_t)AV_RN16(rv40_cells+4*i),
                        (int16_t)AV_RN16(rv40_cells+4*i+2));
                break;
            }
        return 0;
    }
    for (int i = 0; i < 124; ++i) {
        const VLCElem *t;
        if (!i) t = aic_top_vlc;
        else if (i < 91) t = aic_mode1_vlc[i-1];
        else if (i < 111) t = aic_mode2_vlc[i-91];
        else if (i < 118) t = ptype_vlc[i-111];
        else t = btype_vlc[i-118];
        if (t && (t-aic_top_vlc) != AV_RL32(rv40_bases + 4*i))
            return 0;
    }
    return 1;
}

static int syntax(RV34DecContext *r, unsigned trial)
{
    uint8_t data[64 + AV_INPUT_BUFFER_PADDING_SIZE] = { 0 };
    unsigned offset = trial % 8, pos = offset;
    const unsigned kind = trial % 4;
    put(data, &pos, 1, trial % 23 == 0);
    put(data, &pos, 2, kind);
    put(data, &pos, 5, trial % 32);
    put(data, &pos, 2, trial % 29 == 0);
    put(data, &pos, 2, trial % 4);
    put(data, &pos, 1, 0);
    put(data, &pos, 13, rng());
    if (kind >= 2)
        put(data, &pos, 1, trial % 3 == 0);
    for (unsigned i = 0; i < 40; ++i)
        put(data, &pos, 8, rng() >> 24);
    int end = trial % 3 ? pos : offset + trial % 71;
    GetBitContext a, b;
    init_get_bits(&a, data, end);
    skip_bits(&a, offset);
    b = a;
    SliceInfo sa, sb;
    r->s.width = trial % 11 ? 320 : 0;
    r->s.height = trial % 7 ? 240 : 0;
    int left = stock_slice(r, &a, &sa), right = rv40_parse_slice_header(r, &b, &sb);
    if (left != right || memcmp(&sa, &sb, sizeof(sa)) || !same_reader(&a,&b))
        return 1;

    for (unsigned i = 0; i < 64; ++i)
        data[i] = trial % 17 ? rng() >> 24 : 0;
    end = trial % 3 ? 50 + trial % 390 : offset + trial % 36;
    init_get_bits(&a, data, end);
    skip_bits(&a, offset);
    b = a;
    int stride = 7 + trial % 12;
    int8_t aa[128], bb[128];
    for (size_t i = 0; i < sizeof(aa); ++i)
        aa[i] = (int)(rng() % 10) - 1;
    int pattern = rv40_aic_table_index[trial % MODE2_PATTERNS_NUM];
    aa[1] = pattern >> 4 & 15;
    aa[2] = pattern & 15;
    aa[stride] = pattern >> 8;
    memcpy(bb,aa,sizeof(aa));
    r->s.first_slice_line = trial % 3 == 0;
    r->intra_types_stride = stride;
    left = stock_intra(r, &a, aa + stride + 1);
    right = rv40_decode_intra_types(r, &b, bb + stride + 1);
    if (left != right || memcmp(aa,bb,sizeof(aa)) || !same_reader(&a,&b))
        return 2;

    int types[25];
    for (int i = 0; i < 25; ++i)
        types[i] = rng() % RV34_MB_TYPES;
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(r->avail_cache); ++i)
        r->avail_cache[i] = rng() >> 31;
    r->mb_type = types;
    r->s.mb_stride = r->s.mb_height = 5;
    r->s.mb_num = 25;
    r->s.mb_x = r->s.mb_y = 2;
    r->s.pict_type = trial & 1 ? AV_PICTURE_TYPE_P : AV_PICTURE_TYPE_B;
    init_get_bits(&r->gb, data, end);
    skip_bits(&r->gb, offset);
    b = r->gb;
    int run = trial % 4;
    r->mb_skip_run = run;
    left = stock_mb(r);
    int after = r->mb_skip_run;
    a = r->gb;
    r->gb = b;
    r->mb_skip_run = run;
    right = rv40_decode_mb_info(r);
    if (left != right || after != r->mb_skip_run || !same_reader(&a,&r->gb))
        return 3;
    return 0;
}

enum { MB = 32, PIX = 8192 };
typedef struct Picture {
    uint8_t data[3][PIX], chroma[MB];
    uint16_t motion[MB], luma[MB];
} Picture;

static void bind(RV34DecContext *r, Picture *p)
{
    for (int c = 0; c < 3; ++c) {
        int side = c ? 8 : 16, stride = c ? r->s.uvlinesize : r->s.linesize;
        r->s.cur_pic.data[c] = p->data[c] + (stride < 0 ? -(side*r->s.mb_height-1)*stride : 0);
    }
    r->cbp_chroma = p->chroma;
    r->deblock_coefs = p->motion;
    r->cbp_luma = p->luma;
}

static int filter(RV34DecContext *r, unsigned trial)
{
    Picture a, b;
    uint32_t types[MB];
    int8_t q[MB];
    MpegEncContext *s = &r->s;
    s->mb_width = 1 + trial % 4;
    s->mb_height = 1 + trial/4 % 4;
    s->mb_stride = s->mb_width + 1 + trial % 2;
    s->width = trial % 3 ? s->mb_width * 16 : 320;
    s->height = trial % 3 ? s->mb_height * 16 : 256;
    s->linesize = (s->mb_width*16 + 8) * (trial & 2 ? -1 : 1);
    s->uvlinesize = (s->mb_width*8 + 4) * (trial & 4 ? -1 : 1);
    s->cur_pic.mb_type = types;
    s->cur_pic.qscale_table = q;
    for (int i = 0; i < MB; ++i) {
        types[i] = i % 4 == trial % 4 ? MB_TYPE_INTRA : (i+1) % 4 == trial % 4 ? MB_TYPE_SEPARATE_DC : 0;
        q[i] = rng() >> 27;
        a.motion[i] = rng() >> 16;
        a.luma[i] = rng() >> 16;
        a.chroma[i] = rng() >> 24;
    }
    for (int c = 0; c < 3; ++c)
        for (int i = 0; i < PIX; ++i) {
            int noise = rng() >> 24;
            a.data[c][i] = trial & 1 ? noise : 100 + (i % 4) + (noise & 7);
        }
    memcpy(&b, &a, sizeof(a));
    for (int row = 0; row < s->mb_height; ++row) {
        bind(r,&a);
        stock_filter(r,row);
        bind(r,&b);
        rv40_loop_filter(r,row);
        if (memcmp(&a,&b,sizeof(a)))
            return 4;
    }
    return 0;
}

int main(void)
{
    RV34DecContext *r = calloc(1, sizeof(*r));
    AVCodecContext av = {0};
    r->s.avctx = &av;
    av_log_set_level(AV_LOG_QUIET);
    ff_rv40dsp_init(&r->rdsp);
    if (!tables())
        return 1;
    for (unsigned i = 0; i < 4096; ++i) {
        int bad = syntax(r, i);
        if (!bad && i < 512) bad = filter(r,i);
        if (bad) {
            fprintf(stderr, "RV40 callback %d mismatched trial %u\n", bad, i);
            return 1;
        }
    }
    free(r);
    puts("23,590 VLC cells, 12,288 syntax callbacks and 512 multi-plane pictures matched stock");
    return 0;
}
