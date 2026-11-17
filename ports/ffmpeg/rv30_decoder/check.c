/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define rv30_parse_slice_header stock_slice
#define rv30_decode_intra_types stock_intra
#define rv30_decode_mb_info stock_type
#define rv30_loop_filter stock_filter
#include "stock_rv30.h"
#undef rv30_parse_slice_header
#undef rv30_decode_intra_types
#undef rv30_decode_mb_info
#undef rv30_loop_filter
#include "rv30_decoder_adapter.h"

static uint32_t random_word(void)
{
    static uint32_t state = 30417;
    state = state * 1664525U + 1013904223U;
    return state;
}

static void put(uint8_t *p, unsigned *at, unsigned width, unsigned value)
{
    while (width--) {
        p[*at / 8] |= (value >> width & 1) << (7 - *at % 8);
        ++*at;
    }
}

static void ue(uint8_t *p, unsigned *at, unsigned val)
{
    unsigned n = val + 1;
    for (int bit = av_log2(n) - 1; bit >= 0; --bit)
        put(p, at, 2, n >> bit & 1);
    put(p, at, 1, 1);
}

static int same_reader(const GetBitContext *a, const GetBitContext *b)
{
    uint8_t left[24] = { 0 }, right[24] = { 0 };
    vive_ff_load_bits(left, a);
    vive_ff_load_bits(right, b);
    return !memcmp(left, right, sizeof(left));
}

static int syntax(RV34DecContext *r, unsigned trial)
{
    uint8_t data[96 + AV_INPUT_BUFFER_PADDING_SIZE] = { 0 }, extra[24];
    const unsigned prefix = trial % 8;
    unsigned at = prefix;
    GetBitContext a, b;
    SliceInfo sa, sb;
    for (unsigned i = 0; i < sizeof(extra); ++i)
        extra[i] = random_word() >> 24;
    r->s.avctx->extradata = extra;
    r->s.avctx->extradata_size = trial % 25;
    r->orig_width = 16 * (trial % 181);
    r->orig_height = 16 * ((trial * 73) % 111);
    r->max_rpr = trial % 8;
    put(data, &at, 3, trial % 17 == 0);
    put(data, &at, 2, trial % 4);
    put(data, &at, 1, trial % 13 == 0);
    put(data, &at, 5, trial % 32);
    put(data, &at, 1, 1);
    put(data, &at, 13, random_word());
    put(data, &at, av_log2(r->max_rpr) + 1, trial / 8);
    put(data, &at, 16, random_word());
    int end = trial % 3 ? at : prefix + trial % (at - prefix);
    init_get_bits(&a, data, end);
    skip_bits(&a, prefix);
    b = a;
    int ar = stock_slice(r, &a, &sa), br = rv30_parse_slice_header(r, &b, &sb);
    if (ar != br || memcmp(&sa, &sb, sizeof(sa)) || !same_reader(&a, &b))
        return 1;

    memset(data, 0, sizeof(data));
    at = prefix;
    for (int pair = 0; pair < 8; ++pair)
        ue(data, &at, !pair ? trial % 97 : random_word() % 81);
    if (trial % 11 == 0)
        memset(data, 0, sizeof(data));
    end = trial % 3 ? at : prefix + trial % (at - prefix);
    init_get_bits(&a, data, end);
    skip_bits(&a, prefix);
    b = a;
    int stride = 6 + trial % 11, origin = stride + 1;
    int8_t ia[160], ib[160];
    for (unsigned i = 0; i < sizeof(ia); ++i)
        ia[i] = (int)(random_word() % 10) - 1;
    memcpy(ib, ia, sizeof(ib));
    r->intra_types_stride = stride;
    ar = stock_intra(r, &a, ia + origin);
    br = rv30_decode_intra_types(r, &b, ib + origin);
    if (ar != br || !same_reader(&a, &b) || memcmp(ia, ib, sizeof(ia)))
        return 2;
    r->s.pict_type = trial & 1 ? AV_PICTURE_TYPE_B : AV_PICTURE_TYPE_P;
    init_get_bits(&r->gb, data, end);
    skip_bits(&r->gb, prefix);
    b = r->gb;
    ar = stock_type(r);
    a = r->gb;
    r->gb = b;
    br = rv30_decode_mb_info(r);
    if (ar != br || !same_reader(&a, &r->gb))
        return 3;
    return 0;
}

enum { MB = 32, PIXELS = 8192 };
typedef struct Picture {
    uint8_t p[3][PIXELS];
    uint16_t coeff[MB];
    uint8_t chroma[MB];
} Picture;

static void bind_picture(RV34DecContext *r, Picture *p, int rows)
{
    for (int c = 0; c < 3; ++c) {
        int side = c ? 8 : 16, stride = c ? r->s.uvlinesize : r->s.linesize;
        r->s.cur_pic.data[c] = p->p[c] + (stride < 0 ? -(side * rows - 1) * stride : 0);
    }
    r->deblock_coefs = p->coeff;
    r->cbp_chroma = p->chroma;
}

static int filter(RV34DecContext *r, unsigned trial)
{
    Picture a, b;
    uint32_t kinds[MB];
    int8_t qp[MB];
    int w = 1 + trial % 4, rows = 1 + trial / 4 % 4, pitch = w + 1 + trial % 2;
    r->s.mb_width = w;
    r->s.mb_stride = pitch;
    r->s.linesize = (16 * w + 7) * (trial & 2 ? -1 : 1);
    r->s.uvlinesize = (8 * w + 5) * (trial & 4 ? -1 : 1);
    for (int i = 0; i < MB; ++i) {
        kinds[i] = (i + trial) % 5 < 3 ? 0 : ((i + trial) % 5 == 3 ? MB_TYPE_INTRA : MB_TYPE_SEPARATE_DC);
        qp[i] = random_word() >> 27;
        a.coeff[i] = random_word() >> 16;
        a.chroma[i] = random_word() >> 24;
    }
    r->s.cur_pic.mb_type = kinds;
    r->s.cur_pic.qscale_table = qp;
    for (int c = 0; c < 3; ++c)
        for (int i = 0; i < PIXELS; ++i)
            a.p[c][i] = random_word() >> 24;
    memcpy(&b, &a, sizeof(a));
    for (int row = 0; row < rows; ++row) {
        bind_picture(r, &a, rows);
        stock_filter(r, row);
        bind_picture(r, &b, rows);
        rv30_loop_filter(r, row);
        if (memcmp(&a, &b, sizeof(a)))
            return 4;
    }
    return 0;
}

int main(void)
{
    RV34DecContext *r = calloc(1, sizeof(*r));
    AVCodecContext av = { 0 };
    r->s.avctx = &av;
    av_log_set_level(AV_LOG_QUIET);
    for (unsigned i = 0; i < 4096; ++i) {
        int result = syntax(r, i);
        if (!result && i < 512)
            result = filter(r, i);
        if (result) {
            fprintf(stderr, "RV30 callback %d mismatched at trial %u\n", result, i);
            return 1;
        }
    }
    free(r);
    puts("12,288 syntax calls and 512 multi-plane pictures matched stock, including cursor and partial writes");
    return 0;
}
