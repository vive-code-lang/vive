/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavcodec/dovi_rpu.h"
#include "libavcodec/put_golomb.h"
#include <vive_dovi_encoder_bits_adapter.h>
#include <vive_dovi_encoder_mapping_adapter.h>
#include "stock_mapping.h"

static uint32_t seed = 0x821117u;
static uint32_t sample(void)
{
    seed ^= seed << 13;
    seed ^= seed >> 17;
    seed ^= seed << 5;
    return seed;
}

static uint64_t coefficient(const AVDOVIRpuDataHeader *hdr, int is_signed)
{
    if (hdr->coef_data_type == RPU_COEFF_FLOAT) {
        uint64_t hi = sample();
        return (hi << 32) | sample();
    }
    const unsigned shift = hdr->coef_log2_denom;
    int integer = is_signed ? (int)(sample() % 63) - 31 : sample() % 128;
    return ((uint64_t)integer << shift) | (sample() & ((UINT64_C(1) << shift) - 1));
}

static void fixture(int n, AVDOVIRpuDataHeader *hdr, AVDOVIDataMapping *map)
{
    hdr->coef_data_type = n % 3 == 0;
    hdr->coef_log2_denom = hdr->coef_data_type ? 32 : 13 + n % 20;
    hdr->bl_bit_depth = 8 + n % 9;
    hdr->el_bit_depth = 8 + (n / 3) % 9;
    const unsigned max_bl = (1u << hdr->bl_bit_depth) - 1;
    map->mapping_color_space = sample() % 8;
    map->mapping_chroma_format_idc = sample() % 4;
    map->num_x_partitions = 1 + sample() % 512;
    map->num_y_partitions = 1 + sample() % 512;
    map->nlq_method_idc = (n / 3) % 3 - 1;
    map->nlq_pivots[0] = sample() & max_bl;
    unsigned nlq_delta = sample() & max_bl;
    map->nlq_pivots[1] = FFMIN(UINT16_MAX, map->nlq_pivots[0] + nlq_delta);

    for (int c = 0; c < 3; c++) {
        AVDOVIReshapingCurve *curve = &map->curves[c];
        unsigned pivot = 0;
        curve->num_pivots = 2 + sample() % AV_DOVI_MAX_PIECES;
        for (int i = 0; i < curve->num_pivots; i++) {
            unsigned delta = sample() & max_bl;
            pivot = FFMIN(UINT16_MAX, pivot + delta);
            curve->pivots[i] = pivot;
        }
        for (int i = 0; i + 1 < curve->num_pivots; i++) {
            curve->mapping_idc[i] = sample() % 2;
            curve->poly_order[i] = 1 + sample() % 2;
            for (int k = 0; k < 3; k++)
                curve->poly_coef[i][k] = coefficient(hdr, 1);
            curve->mmr_order[i] = 1 + sample() % 3;
            curve->mmr_constant[i] = coefficient(hdr, 1);
            for (int j = 0; j < 3; j++)
                for (int k = 0; k < 7; k++)
                    curve->mmr_coef[i][j][k] = coefficient(hdr, 1);
        }
        AVDOVINLQParams *nlq = &map->nlq[c];
        nlq->nlq_offset = sample() & ((1u << hdr->el_bit_depth) - 1);
        nlq->vdr_in_max = coefficient(hdr, 0);
        nlq->linear_deadzone_slope = coefficient(hdr, 0);
        nlq->linear_deadzone_threshold = coefficient(hdr, 0);
    }
}

int main(void)
{
    int cases = 0;
    for (int n = 0; n < 600; n++) {
        AVDOVIRpuDataHeader hdr = {0};
        AVDOVIDataMapping map = {0};
        uint64_t bytes;
        int bits[2];
        uint8_t out[2][16384] = {{0}};
        fixture(n, &hdr, &map);
        if (!vive_dovi_encode_mapping_budget((uintptr_t)&map, &bytes) || bytes != stock_budget(&map))
            return 1;
        for (int j = 0; j < 2; j++) {
            PutBitContext pb;
            int prefix = n % 32;
            init_put_bits(&pb, out[j], sizeof(out[j]));
            put_bits63(&pb, prefix, 0x55555555 & ((UINT64_C(1) << prefix) - 1));
            if (!j)
                stock_write(&pb, &hdr, &map);
            else if (!vive_dovi_encode_mapping((uintptr_t)&pb, (uintptr_t)&hdr, (uintptr_t)&map))
                return 2;
            bits[j] = put_bits_count(&pb);
            flush_put_bits(&pb);
        }
        if (bits[0] != bits[1] || memcmp(out[0], out[1], sizeof(out[0]))) {
            fprintf(stderr, "mapping %d differs at %d vs %d bits\n", n, bits[0], bits[1]);
            return 3;
        }
        cases++;
    }
    printf("%d mapping payloads, bit lengths and capacity estimates matched FFmpeg\n", cases);
    return 0;
}
