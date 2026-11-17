/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include "config.h"
#include "libavutil/internal.h"
#define decode_header stock_header
#define unpack_coeffs stock_unpack
#include "libavcodec/snowdec.c"
#undef decode_header
#undef unpack_coeffs
#include "snow_decoder.h"
#include "entropy_adapter.h"
#include "header_adapter.h"
#include "coefficients_adapter.h"

enum { W = 12, H = 9, CELLS = (W+1)*H+1, STRIDE = W+5 };
static SnowContext ctx[2];
static AVCodecContext av[2];
static uint32_t rnd = 0x463fd710;
static uint32_t draw(void) { rnd ^= rnd << 13; rnd ^= rnd >> 17; return rnd ^= rnd << 5; }
static void bad(int t, const char *what)
{
    fprintf(stderr, "Snow syntax trial %d failed %s\n", t, what); exit(1);
}
static void same_coder(int t)
{
    const RangeCoder *a = &ctx[0].c, *b = &ctx[1].c;
    if (a->low != b->low || a->range != b->range || a->bytestream != b->bytestream ||
        a->overread != b->overread) bad(t, "coder cursor");
}
int main(void)
{
    int accepted = 0, rejected = 0;
    av_log_set_level(AV_LOG_QUIET);
    for (int t = 0; t < 1536; t++) {
        uint8_t data[97 + AV_INPUT_BUFFER_PADDING_SIZE] = {0};
        for (int i = 0; i < 97; i++) data[i] = t % 17 == 0 ? 255 : t % 13 ? draw() : 0;
        int limit = draw() % 97;
        memset(ctx, 0, sizeof(ctx)); memset(av, 0, sizeof(av));
        SnowContext *a = &ctx[0], *b = &ctx[1];
        a->avctx = &av[0]; av[0].width = 32 + draw() % 1000; av[0].height = 16 + draw() % 600;
        a->always_reset = t & 1; a->nb_planes = 3; a->chroma_h_shift = a->chroma_v_shift = 1;
        a->spatial_decomposition_count = 1 + (t % 3); a->mv_scale = t % 8;
        a->block_max_depth = t & 1; a->max_ref_frames = 1 + (t % 4);
        ff_snow_reset_contexts(a); ff_init_range_decoder(&a->c, data, limit);
        ff_build_rac_states(&a->c, 0.05 * (1LL << 32), 248);
        av[1] = av[0]; *b = *a; b->avctx = &av[1];
        int rc = stock_header(a), newer = decode_header(b);
        b->avctx = a->avctx;
        if (rc != newer || av[0].pix_fmt != av[1].pix_fmt || memcmp(a,b,sizeof(*a))) bad(t,"picture header");
        b->avctx = &av[1]; accepted += rc >= 0; rejected += rc < 0;

        int width = 2 + draw() % (W-1), height = 2 + draw() % (H-1);
        x_and_coeff coeffs[2][2][CELLS];
        memset(coeffs, 0xd3, sizeof(coeffs));
        SubBand bands[2][2] = {0};
        for (int j = 0; j < 2; j++) {
            int ww = j ? width : (width + 1) / 2, hh = j ? height : (height + 1) / 2;
            for (int k = 0; k < 2; k++) {
                SubBand *band = &bands[k][j]; memset(band->state,128,sizeof(band->state));
                band->width = ww; band->height = hh; band->x_coeff = coeffs[k][j];
                (k ? unpack_coeffs : stock_unpack)(&ctx[k],band,j ? &bands[k][0] : NULL, j);
            }
            same_coder(t);
            if (memcmp(coeffs[0][j], coeffs[1][j], sizeof(coeffs[0][j])) ||
                memcmp(bands[0][j].state, bands[1][j].state, sizeof(bands[0][j].state))) bad(t,"sparse band");
        }
        IDWTELEM pixels[2][2*H][STRIDE], *lines[2][2*H];
        int indices[2] = {0}, split = 1 + draw() % (height-1);
        for (int i = 0; i < 2*H; i++) for (int x=0; x<STRIDE; x++)
            pixels[0][i][x] = pixels[1][i][x] = (int16_t)draw();
        for (int k = 0; k < 2; k++) {
            for (int i = 0; i < 2*H; i++) lines[k][i] = pixels[k][i];
            SubBand *band = &bands[k][1];
            band->qlog = (t % 79) - 32; band->stride_line = 2; band->buf_x_offset = 2;
            band->ibuf = t & 1 ? NULL : &pixels[k][0][0]; ctx[k].spatial_idwt_buffer = NULL;
            ctx[k].qlog = t % 3 ? t % 511 : LOSSLESS_QLOG; ctx[k].qbias = t % 255 - 127;
        }
        for (int part = 0; part < 2; part++) for (int mode = 0; mode < 3; mode++) {
            int start = part ? split : 0, stop = part ? height : split;
            for (int k = 0; k < 2; k++) {
                SubBand *band = &bands[k][1]; slice_buffer pool = {.line = lines[k]};
                if (k) {
                    int next = snow_project(&ctx[k],band,&pool,mode,start,stop,indices[k],t & 1);
                    if (!mode) indices[k] = next;
                } else if (!mode) decode_subband_slice_buffered(&ctx[k],band,&pool,start,stop,&indices[k]);
                else if (mode == 1) dequantize_slice_buffered(&ctx[k],&pool,band,NULL,0,start,stop);
                else correlate_slice_buffered(&ctx[k],&pool,band,NULL,0,1,t & 1,start,stop);
            }
            if (indices[0] != indices[1] || memcmp(pixels[0],pixels[1],sizeof(pixels[0]))) bad(t,"reconstructed band rows");
        }
    }
    printf("1536 Snow syntax trials matched, %d admitted headers, %d rejected, 3072 sparse bands\n",
           accepted, rejected);
    return 0;
}
