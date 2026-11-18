/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Compare the original inline helpers with their checked replacements. */
#include <float.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include "config.h"
#define pos_pow34 stock_pos_pow34
#define quant stock_quant
#define find_max_val stock_find_max_val
#define find_min_book stock_find_min_book
#define find_form_factor stock_find_form_factor
#define coef2minsf stock_coef2minsf
#define coef2maxsf stock_coef2maxsf
#define quant_array_idx stock_quant_array_idx
#define bval2bmax stock_bval2bmax
#define lcg_random stock_lcg_random
#include "libavcodec/aacenc_utils.h"
#undef pos_pow34
#undef quant
#undef find_max_val
#undef find_min_book
#undef find_form_factor
#undef coef2minsf
#undef coef2maxsf
#undef quant_array_idx
#undef bval2bmax
#undef lcg_random
#include "aac_quant_metrics_adapter.h"
#include "aac_quant_lcg_adapter.h"

enum metric { POWER, QUANT, BOOK, MAXSF, MINSF, BARK, NEAREST, PEAK, FORM, LCG, COUNT };
static const char *const names[] = {
    "power", "quant", "book", "maxsf", "minsf", "bark", "nearest", "peak", "form", "lcg"
};
static unsigned counts[COUNT], differences[COUNT];

static void observe(enum metric m, uint32_t a, uint32_t b, unsigned i, unsigned j)
{
    counts[m]++;
    if (a != b && ++differences[m] <= 4)
        fprintf(stderr, "%s[%u,%u] stock=%08x checked=%08x\n", names[m], i, j, a, b);
}

static uint32_t draw(uint32_t *seed)
{
    /* xorshift32 keeps the test input independent from the AAC LCG. */
    *seed ^= *seed << 13;
    *seed ^= *seed >> 17;
    *seed ^= *seed << 5;
    return *seed;
}

static void scalars(void)
{
    uint32_t rng = 15971;
    for (int i = 0; i < 8192; ++i) {
        uint32_t u = draw(&rng);
        float coef = av_int2float(u & 0x7f7fffff);
        float bark = (int32_t)u * 0x1p-26f;
        float q = ff_aac_pow2sf_tab[160 + i % 81];
        float round = (i & 1) ? ROUND_STANDARD : ROUND_TO_ZERO;
        float val = (u % 262144) * 0x1p-5f;
        observe(POWER, av_float2int(stock_pos_pow34(coef)), av_float2int(pos_pow34(coef)), i, u);
        observe(QUANT, stock_quant(val,q,round), quant(val,q,round), i, u);
        if (coef > 0) {
            observe(MINSF, stock_coef2minsf(coef), coef2minsf(coef), i, u);
            observe(MAXSF, stock_coef2maxsf(coef), coef2maxsf(coef), i, u);
        }
        observe(BARK, av_float2int(stock_bval2bmax(bark)), av_float2int(bval2bmax(bark)), i, u);
        observe(LCG, stock_lcg_random(u), lcg_random(u), i, u);
    }
    /* The float inputs straddle the integer truncation thresholds for each bias. */
    for (int k = 1; k <= 8192; k *= 2) {
        const float biases[] = { ROUND_STANDARD, ROUND_TO_ZERO };
        for (int qi = 160; qi <= 240; qi += 4) {
            float q = ff_aac_pow2sf_tab[qi];
            for (int r = 0; r < 2; r++) {
                float center = powf(k-biases[r],4.f/3.f) / q;
                float x[] = {nextafterf(center,0.f),center,nextafterf(center,INFINITY)};
                for (int j = 0; j < 3; ++j)
                    observe(QUANT,stock_quant(x[j],q,biases[r]),quant(x[j],q,biases[r]),k,qi);
            }
        }
    }
    /* Cover every valid table index, including all 8-bit encoder scales. */
    const int zero = POW_SF2_ZERO + SCALE_ONE_POS - SCALE_DIV_512;
    for (int sf = zero - (int)FF_ARRAY_ELEMS(ff_aac_pow34sf_tab) + 1; sf <= zero; ++sf) {
        float q34 = ff_aac_pow34sf_tab[POW_SF2_ZERO-sf+SCALE_ONE_POS-SCALE_DIV_512];
        for (int k = 0; k <= 17; ++k) {
            float center = FFMAX(0.0f, (k-C_QUANT)/q34);
            float x[] = {nextafterf(center,0.0f), center, nextafterf(center,INFINITY)};
            for (int j = 0; j < 3; ++j)
                observe(BOOK, stock_find_min_book(x[j],sf), find_min_book(x[j],sf), zero-sf, k*3+j);
        }
    }
    for (int p = 1; p < 255; ++p) {
        float x = av_int2float((uint32_t)p << 23);
        float input[] = {nextafterf(x,0.0f), x, nextafterf(x,INFINITY)};
        for (int j = 0; j < 3; ++j) {
            observe(MINSF,stock_coef2minsf(input[j]),coef2minsf(input[j]),p,j);
            observe(MAXSF,stock_coef2maxsf(input[j]),coef2maxsf(input[j]),p,j);
        }
    }
}

static void bands(void)
{
    float data[1024];
    uint32_t rng = 3849;
    const int widths[] = { 3, 4, 7, 8, 12, 13, 28, 31, 64, 127, 128, 192, 512, 1024 };
    const float slopes[] = { 0.5f, 1.0f, 1.5f, 2.f, 3.25f, 6.f };
    const float thresholds[] = { 0.f, 0.5f, 1.0f, 2.0f, 512.f, 0x1p30f };
    for (unsigned size = 0; size < FF_ARRAY_ELEMS(widths); ++size) {
        int width = widths[size];
        for (int group = 1; group <= (width > 128 ? 1 : 8); ++group) {
            for (int pattern = 0; pattern < 5; ++pattern) {
                for (int i = 0; i < 1024; ++i) {
                    float sample = (int32_t)draw(&rng) * 0x1p-28f;
                    data[i] = pattern == 0 ? 0 : pattern == 1 ? 1 :
                              pattern == 2 ? (i % 13 == 0 ? sample : 0) :
                              pattern == 3 ? (i & 1 ? -2.f : 0.5f) : sample;
                }
                observe(PEAK,av_float2int(stock_find_max_val(group,width,data)),
                        av_float2int(find_max_val(group,width,data)),group,width);
                for (unsigned t = 0; t < FF_ARRAY_ELEMS(thresholds); ++t)
                    for (unsigned s = 0; s < FF_ARRAY_ELEMS(slopes); ++s) {
                        float a = stock_find_form_factor(group,width,thresholds[t],data,slopes[s]);
                        float b = find_form_factor(group,width,thresholds[t],data,slopes[s]);
                        observe(FORM,av_float2int(a),av_float2int(b),group*1024+width,
                                pattern*100+t*10+s);
                    }
            }
        }
    }
}

static void nearest(void)
{
    uint32_t rng = 12853;
    const float exceptional[] = { NAN, INFINITY, -INFINITY, -0.f, 0.f, 0x1p-149f, 1.f };
    for (unsigned j = 0; j < FF_ARRAY_ELEMS(exceptional); ++j) {
        for (unsigned n = 0; n <= FF_ARRAY_ELEMS(exceptional); ++n) {
            observe(NEAREST,stock_quant_array_idx(exceptional[j],exceptional,n),
                    quant_array_idx(exceptional[j],exceptional,n),n,j);
        }
    }
    for (int n = 0; n <= 16; ++n) {
        float a[16];
        for (int i = 0; i < n; ++i) a[i] = (float)(i/2-4);
        for (int j = 0; j < 128; ++j) {
            float x = (j < 34) ? j*0.25f-4.25f : (int32_t)draw(&rng)*0x1p-29f;
            observe(NEAREST,stock_quant_array_idx(x,a,n),quant_array_idx(x,a,n),n,j);
        }
    }
}

int main(void)
{
    unsigned errors = 0;
    ff_aac_float_common_init();
    scalars();
    bands();
    nearest();
    for (int m = 0; m < COUNT; ++m) {
        printf("%s %u/%u exact\n", names[m], counts[m]-differences[m], counts[m]);
        errors += differences[m];
    }
    return errors != 0;
}
