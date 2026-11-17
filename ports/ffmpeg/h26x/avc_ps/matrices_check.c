/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define HAVE_AV_CONFIG_H 1
#include "config.h"
#include "libavutil/internal.h"
#include "libavcodec/h264_ps.c"
#include "bit_context.h"
#include "vive_avc_ps.h"
#include <stdio.h>

static uint32_t sequence = 264;
static uint32_t word(void)
{
    sequence = 1664525U * sequence + 1013904223U;
    return sequence;
}

bool ff_vive_avps_scaling_diagnostic(uint64_t delta) { return true; }

static int matrices(void)
{
    SPS s = {0};
    PPS p = {0};
    uint8_t bytes[520 + AV_INPUT_BUFFER_PADDING_SIZE];
    uint8_t a4[6][16], b4[6][16], a8[6][64], b8[6][64];
    unsigned count = 16384;
    for (unsigned i = 0; i < count; i++) {
        int is_sps = i & 1, present = i & 14;
        s.scaling_matrix_present = !!(i & 4);
        s.chroma_format_idc = (i >> 3) & 3;
        p.transform_8x8_mode = !!(i & 32);
        memset(s.scaling_matrix4, word() >> 24, sizeof(s.scaling_matrix4));
        memset(s.scaling_matrix8, word() >> 24, sizeof(s.scaling_matrix8));
        memset(a4, word() >> 24, sizeof(a4));
        memset(a8, word() >> 24, sizeof(a8));
        memcpy(b4, a4, sizeof(a4));
        memcpy(b8, a8, sizeof(a8));
        int bits = word() % 4000, start = word() % 8;
        memset(bytes, 0, sizeof(bytes));
        for (int j = 0; j < (bits+7)/8; j++)
            bytes[j] = (i % 9 < 3) ? (i % 3 ? 255 : 0) : word() >> 24;
        GetBitContext gb;
        init_get_bits(&gb, bytes, bits);
        skip_bits_long(&gb, start);
        FFViveH26xBits r = ff_vive_h26x_bits(&gb);
        uint16_t mask;
        int ref = decode_scaling_matrices(&gb, &s, &p, is_sps, present, &mask, a4, a8);
        uint64_t status, next, actual_mask;
        if (!vive_avc_ps_matrices(b4[0], sizeof(b4), b8[0], sizeof(b8),
                                  s.scaling_matrix4[0], sizeof(s.scaling_matrix4),
                                  s.scaling_matrix8[0], sizeof(s.scaling_matrix8),
                                  r.data, r.bytes, r.pos, r.limit, is_sps, s.scaling_matrix_present,
                                  p.transform_8x8_mode, s.chroma_format_idc, present, AVERROR_INVALIDDATA,
                                  &next, &actual_mask, &status) ||
            (int)status != ref || next != get_bits_count(&gb) || mask != actual_mask ||
            memcmp(a4,b4,sizeof(a4)) || memcmp(a8,b8,sizeof(a8))) {
            fprintf(stderr, "scaling case %u status %d/%d, mask %x/%x, cursor %d/%d\n", i,
                    (int)status, ref, (int)actual_mask, mask, (int)next, get_bits_count(&gb));
            return 1;
        }
    }
    printf("%u scaling list statuses, masks, matrices and exact bit offsets match\n", count);
    return 0;
}

static int coefficients(void)
{
    SPS s = {0};
    static PPS ref, actual;
    unsigned count = 0;
    for (int depth = 8; depth <= 14; depth++)
    for (int layout = 0; layout < 8; layout++)
    for (int bypass = 0; bypass <= 1; bypass++)
    for (int x8 = 0; x8 <= 1; x8++) {
        memset(&ref, 0x9e, sizeof(ref));
        s.bit_depth_luma = depth;
        s.transform_bypass = bypass;
        ref.transform_8x8_mode = x8;
        for (int row = 0; row < 6; row++) {
            unsigned seed = (row & layout) + 1;
            for (int x = 0; x < 16; x++)
                ref.scaling_matrix4[row][x] = seed * x + 17;
            for (int x = 0; x < 64; x++)
                ref.scaling_matrix8[row][x] = seed * x + 43;
        }
        actual = ref;
        init_dequant_tables(&ref, &s);
        uint8_t banks[12];
        if (!vive_avc_ps_dequant(actual.scaling_matrix4[0], sizeof(actual.scaling_matrix4),
                                 actual.scaling_matrix8[0], sizeof(actual.scaling_matrix8),
                                 (uint8_t *)actual.dequant4_buffer, sizeof(actual.dequant4_buffer),
                                 (uint8_t *)actual.dequant8_buffer, sizeof(actual.dequant8_buffer),
                                 banks, sizeof(banks), depth, x8, bypass, HAVE_BIGENDIAN) ||
            memcmp(ref.dequant4_buffer,actual.dequant4_buffer,sizeof(ref.dequant4_buffer)) ||
            memcmp(ref.dequant8_buffer,actual.dequant8_buffer,sizeof(ref.dequant8_buffer))) {
            fprintf(stderr, "dequant depth %d layout %d bypass %d transform %d\n", depth, layout, bypass, x8);
            return 1;
        }
        for (int j = 0; j < 6; j++)
            if (ref.dequant4_coeff[j] != ref.dequant4_buffer[banks[j]] ||
                (banks[6+j] < 6 ? ref.dequant8_buffer[banks[6+j]] : NULL) != ref.dequant8_coeff[j])
                return 1;
        for (int shift = -12; shift <= 12; shift++) {
            build_qp_table(&ref, 0, shift, depth);
            if (!vive_avc_ps_chroma_qp(actual.chroma_qp_table[0], sizeof(actual.chroma_qp_table[0]),
                                       depth, shift) || memcmp(ref.chroma_qp_table[0], actual.chroma_qp_table[0],
                                                               sizeof(ref.chroma_qp_table[0])))
                return 1;
        }
        count++;
    }
    printf("%u full physical dequant tables, shared bank identities and chroma offsets match\n", count);
    return 0;
}

int main(void)
{
    av_log_set_level(AV_LOG_QUIET);
    if (matrices() || coefficients())
        return 1;
    return 0;
}
