/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdlib.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/hevc/hevcdec.h"
#include "libavutil/intreadwrite.h"
#include "vive_hevc_cross.h"

static uint32_t rng = 0x3fb781a3;
static uint32_t random_word(void)
{
    rng = rng * 1664525 + 1013904223;
    return rng;
}

static int check_syntax(void)
{
    HEVCLocalContext *stock = calloc(1, sizeof(*stock)), *checked = calloc(1, sizeof(*checked));
    unsigned char data[64 + AV_INPUT_BUFFER_PADDING_SIZE] = { 0 };
    unsigned seen[2] = { 0 };
    for (unsigned trial = 0; trial < 4096; ++trial) {
        for (unsigned i = 0; i < 64; ++i)
            data[i] = random_word() >> 24;
        data[0] &= 0x7f;
        for (unsigned i = 0; i < HEVC_CONTEXTS; ++i)
            stock->cabac_state[i] = (random_word() >> 24) & 127;
        if (ff_init_cabac_decoder(&stock->cc, data, 64) < 0)
            return 1;
        *checked = *stock;
        const unsigned index = trial & 1, permitted = (trial >> 1) & 1;
        const unsigned coded = (trial >> 2) & 1, inter = (trial >> 3) & 1;
        const unsigned mode = (trial >> 4) % 5;
        const unsigned expected_active = permitted && coded && (inter || mode == 4);
        const int previous = (int)(trial % 19) - 9;
        checked->tu.res_scale_val = previous;
        int factor = previous;
        if (expected_active) {
            const int length = ff_hevc_log2_res_scale_abs(stock, index);
            const int sign = length ? ff_hevc_res_scale_sign_flag(stock, index) : 0;
            factor = length ? (sign ? -1 : 1) * (1 << (length - 1)) : 0;
            seen[index] |= 1U << (length + sign * 4);
        }
        uint64_t active;
        if (!vive_hevc_cross_begin((uintptr_t)checked, index+1, permitted, coded, inter ? MODE_INTER : MODE_INTRA,
                                   MODE_INTER, mode, &active) || active != expected_active ||
            checked->tu.res_scale_val != factor || checked->cc.low != stock->cc.low ||
            checked->cc.range != stock->cc.range || checked->cc.bytestream != stock->cc.bytestream ||
            memcmp(stock->cabac_state, checked->cabac_state, HEVC_CONTEXTS))
            return 2;
    }
    free(stock);
    free(checked);
    return seen[0] == 511 && seen[1] == 511 ? 0 : 3;
}

static int check_planes(void)
{
    uint8_t luma[2048], chroma[2048], expected[2048];
    const int scales[] = { -8, -4, -2, -1, 0, 1, 2, 4, 8 };
    for (unsigned side = 4; side <= 32; side *= 2)
        for (unsigned big = 0; big < 2; ++big)
            for (unsigned add = 0; add < 2; ++add)
              for (unsigned plane = 0; plane < 2; ++plane)
                for (unsigned k = 0; k < FF_ARRAY_ELEMS(scales); ++k) {
                    memset(luma, 0x2d, sizeof(luma));
                    memset(chroma, 0x73, sizeof(chroma));
                    uint8_t *output = plane ? chroma : luma;
                    memcpy(expected, output, sizeof(expected));
                    for (unsigned i = 0; i < side * side; ++i) {
                        int16_t y = i == 0 ? INT16_MIN : i == 1 ? INT16_MAX : random_word() >> 16;
                        int16_t c = i < 2 ? y : random_word() >> 16;
                        const int v = (add ? (plane ? c : y) : 0) + ((scales[k] * y) >> 3);
                        if (big) {
                            AV_WB16(luma + 2 * i, y); AV_WB16(chroma + 2 * i, c);
                            AV_WB16(expected + 2 * i, v);
                        } else {
                            AV_WL16(luma + 2 * i, y); AV_WL16(chroma + 2 * i, c);
                            AV_WL16(expected + 2 * i, v);
                        }
                    }
                    if (!vive_hevc_cross_apply(luma, 2 * side * side, chroma, 2 * side * side,
                                               (int64_t)scales[k], add, big, plane) ||
                        memcmp(output, expected, sizeof(expected)))
                        return 4;
                }
    return 0;
}

int main(void)
{
    int status = check_syntax();
    if (!status)
        status = check_planes();
    if (!status)
        puts("4096 CABAC states and 288 signed prediction blocks matched");
    return status;
}
