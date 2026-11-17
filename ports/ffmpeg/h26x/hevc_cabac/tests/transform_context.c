/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include "libavcodec/hevc/cabac.c"

static HEVCLocalContext lc;
static unsigned step(unsigned *seed)
{
    *seed = *seed * 1664525u + 1013904223u;
    return *seed >> 8;
}

int main(void)
{
    /* Include the decoder to exercise its private transform-skip and RDPCM readers. */
    static int (*const read[])(HEVCLocalContext *, int) = {
        ff_hevc_split_transform_flag_decode, ff_hevc_cbf_cb_cr_decode, ff_hevc_cbf_luma_decode,
        hevc_transform_skip_flag_decode, explicit_rdpcm_flag_decode, explicit_rdpcm_dir_flag_decode,
        ff_hevc_log2_res_scale_abs, ff_hevc_res_scale_sign_flag
    };
    const unsigned counts[] = { 3, 5, 5, 3, 3, 3, 2, 2 };
    unsigned rows = 0;
    for (unsigned seed = 0; seed < 512; seed++) {
        unsigned random = seed + 1;
        uint8_t input[512 + AV_INPUT_BUFFER_PADDING_SIZE] = {0};
        for (unsigned i = 0; i < 512; i++) input[i] = step(&random);
        input[0] &= 127;
        if (ff_init_cabac_decoder(&lc.cc, input, 512) < 0) return 1;
        for (unsigned i = 0; i < HEVC_CONTEXTS; i++) lc.cabac_state[i] = step(&random) & 127;
        for (int op = 0; op < FF_ARRAY_ELEMS(read); op++)
            for (unsigned k = 0; k < counts[op]; k++) {
                unsigned operand = op ? k : 5 - k;
                int value = read[op](&lc, operand);
                uint32_t fields[] = { seed, op, operand, value, (unsigned)lc.cc.low, lc.cc.range,
                                      (unsigned)(lc.cc.bytestream - input) };
                fwrite(fields, sizeof(fields), 1, stdout);
                fwrite(lc.cabac_state, sizeof(lc.cabac_state), 1, stdout);
                rows++;
            }
    }
    fprintf(stderr, "%u\n", rows);
    return ferror(stdout);
}
