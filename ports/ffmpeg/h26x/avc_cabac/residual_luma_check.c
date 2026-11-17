/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Compile against stock h264_cabac.c. Both schedules use the selected block
 * reader. Distinct quantization rows and sentinel-filled unused blocks make
 * differences in dispatch, scan position and cache footprint observable. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/h264_cabac.c"
#ifdef CHECK_SURFACE_COEFFICIENTS
#define decode_cabac_residual_dc checked_dc
#define decode_cabac_residual_dc_422 checked_dc_422
#define decode_cabac_residual_nondc checked_nondc
#include "avc_cabac_residual_adapter.h"
#endif
#define decode_cabac_luma_residual checked_luma
#include "avc_cabac_residual_luma_adapter.h"
#undef decode_cabac_luma_residual

static uint32_t seed = 2647;
static uint32_t draw(void)
{
    seed = seed * 1664525U + 1013904223U;
    return seed;
}

int main(void)
{
    static H264Context h;
    static H264SliceContext a, b;
    static SPS sps;
    static PPS pps;
    uint8_t input[2048 + AV_INPUT_BUFFER_PADDING_SIZE], scan4[16], scan64[64];
    const int modes[] = { MB_TYPE_INTRA16x16, MB_TYPE_INTRA4x4, MB_TYPE_16x16,
                          MB_TYPE_INTRA4x4 | MB_TYPE_8x8DCT, MB_TYPE_16x16 | MB_TYPE_8x8DCT };
    int cases = 0;

    h.ps.sps = &sps;
    h.ps.pps = &pps;
    for (int i = 0; i < 64; ++i)
        scan64[i] = (i * 13) & 63;
    for (int i = 0; i < 16; ++i)
        scan4[i] = (i * 5) & 15;
    for (int bank = 0; bank < 6; ++bank) {
        pps.dequant4_coeff[bank] = pps.dequant4_buffer[bank];
        pps.dequant8_coeff[bank] = pps.dequant8_buffer[bank];
        for (int qp = 0; qp <= QP_MAX_NUM; ++qp) {
            for (int i = 0; i < 64; ++i)
                pps.dequant8_buffer[bank][qp][i] = (53 + bank * 11 + i) * (qp + 1);
            for (int i = 0; i < 16; ++i)
                pps.dequant4_buffer[bank][qp][i] = (19 + bank * 7 + i) * (qp + 1);
        }
    }

    for (int shift = 0; shift < 2; ++shift)
    for (int field = 0; field < 2; ++field)
    for (int chroma = 0; chroma <= 3; ++chroma)
    for (int plane = 0; plane < (chroma == 3 ? 3 : 1); ++plane)
    for (int mode = 0; mode < FF_ARRAY_ELEMS(modes); ++mode)
    for (int cbp = 0; cbp < 16; ++cbp) {
        uint16_t stock_pattern = draw(), checked_pattern = stock_pattern;
        h.pixel_shift = shift;
        sps.chroma_format_idc = chroma;
        a.qscale = 3 + (draw() % 11);
        a.chroma_qp[0] = 16 + (draw() % 7);
        a.chroma_qp[1] = 29 + (draw() % 9);
        a.mb_field_decoding_flag = field;
        a.left_cbp = draw();
        a.top_cbp = draw();
        for (int i = 0; i < 2048; ++i)
            input[i] = draw() >> 24;
        input[0] &= 0x7f;
        memset(input + 2048, 0, AV_INPUT_BUFFER_PADDING_SIZE);
        for (int i = 0; i < sizeof(a.cabac_state); ++i)
            a.cabac_state[i] = (draw() >> 24) % 126;
        for (int i = 0; i < sizeof(a.non_zero_count_cache); ++i)
            a.non_zero_count_cache[i] = (draw() >> 24) % 17;
        memset(a.mb, 0x55, sizeof(a.mb));
        memset(a.mb_luma_dc, 0x66, sizeof(a.mb_luma_dc));
        if (ff_init_cabac_decoder(&a.cabac, input, 2048) < 0)
            return 2;
        b = a;
        h.cbp_table = &stock_pattern;
        decode_cabac_luma_residual(&h, &a, scan4, scan64, shift, modes[mode], cbp, plane);
        h.cbp_table = &checked_pattern;
        checked_luma(&h, &b, scan4, scan64, shift, modes[mode], cbp, plane);
        if (memcmp(&a, &b, sizeof(a)) || stock_pattern != checked_pattern) {
            fprintf(stderr, "luma mismatch at shift %d field %d chroma %d plane %d mode %d cbp %x\n",
                    shift, field, chroma, plane, mode, cbp);
            return 1;
        }
        ++cases;
    }
    printf("%d luma macroblock schedules match FFmpeg state and coefficients\n", cases);
    return 0;
}
