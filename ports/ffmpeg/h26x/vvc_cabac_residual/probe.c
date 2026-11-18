/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include "libavutil/mem.h"
#include "libavcodec/vvc/cabac.h"
#include "libavcodec/vvc/ctu.h"

static uint32_t prng;
static uint32_t random_word(void)
{
    prng ^= prng << 13;
    prng ^= prng >> 17;
    return prng ^= prng << 5;
}

static uint8_t stream[65536 + AV_INPUT_BUFFER_PADDING_SIZE];
static int coefficients[64 * 64 + 2];
static VVCLocalContext local;
static VVCFrameContext frame;
static SliceContext slice;
static CodingUnit cu;
static EntryPoint ep;
static H266RawSPS params;
static H266RawSliceHeader header;
static VVCSPS sps;
static void value(int64_t x) { fwrite(&x, sizeof(x), 1, stdout); }

static int trial(unsigned id)
{
    const int shape = id % 49, lw = shape % 7, lh = shape / 7;
    /* A one-sample dimension requires a 1x16 or 16x1 coefficient group. */
    if ((!lw || !lh) && lw + lh < 4) return 0;
    prng = (id + 1) * UINT32_C(0x9e3779b9);
    for (int i = 0; i < sizeof(stream); ++i)
        stream[i] = random_word();
    stream[0] &= 0x7f;
    for (int i = 0; i < VVC_CONTEXTS; ++i) {
        unsigned r = random_word(), p = 1 + (r & 63) + ((r >> 8) & 63);
        ep.cabac_state[i].state[0] = p << 3;
        ep.cabac_state[i].state[1] = p << 7;
        ep.cabac_state[i].shift[0] = 2 + ((r >> 16) & 3);
        ep.cabac_state[i].shift[1] = ep.cabac_state[i].shift[0] + 3 + ((r >> 20) & 3);
    }
    if (ff_init_cabac_decoder(&ep.cc, stream, sizeof(stream) - AV_INPUT_BUFFER_PADDING_SIZE) < 0)
        return 1;
    const unsigned mode = id / 49;
    const int component = (shape + mode) % 3;
    unsigned flags = random_word();
    params.sps_mts_enabled_flag = !!(flags & 1);
    params.sps_rrc_rice_extension_flag = !!(flags & 2);
    params.sps_persistent_rice_adaptation_enabled_flag = !!(flags & 4);
    cu.sbt_flag = !!(flags & 8);
    cu.bdpcm_flag[component] = !!(flags & 16);
    cu.cb_width = 1 << lw;
    cu.cb_height = 1 << lh;
    sps.bit_depth = 8 + 2 * (mode % 5);
    sps.log2_transform_range = 15 + (mode % 4);
    ep.stat_coeff[0] = flags % 4;
    ep.stat_coeff[1] = (flags >> 4) % 4;
    ep.stat_coeff[2] = (flags >> 8) % 4;
    header.sh_slice_type = mode % 3;
    header.sh_dep_quant_used_flag = !!(flags & 32);
    header.sh_sign_data_hiding_used_flag = !!(flags & 64);
    header.sh_reverse_last_sig_coeff_flag = !!(flags & 128);
    header.sh_ts_residual_coding_disabled_flag = mode % 3 == 2;
    header.sh_ts_residual_coding_rice_idx_minus1 = flags % 5;
    local.parse.mts_dc_only = local.parse.lfnst_dc_only = 1;
    local.parse.mts_zero_out_sig_coeff_flag = local.parse.lfnst_zero_out_sig_coeff_flag = 1;
    TransformBlock tb = { .c_idx = component, .ts = mode % 3 && lw <= 5 && lh <= 5,
                          .tb_width = 1 << lw, .tb_height = 1 << lh, .log2_tb_width = lw, .log2_tb_height = lh,
                          .max_scan_x = mode % 2 ? -1 : 0, .max_scan_y = mode % 2 ? -1 : 0,
                          .min_scan_x = -10, .min_scan_y = -11, .coeffs = coefficients + 1 };
    const int n = tb.tb_width * tb.tb_height;
    for (int i = 0; i < n + 2; i++) coefficients[i] = 0xa0feed;
    int ret = ff_vvc_residual_coding(&local, &tb);
    value(id); value(ret); value(tb.min_scan_x); value(tb.min_scan_y); value(tb.max_scan_x); value(tb.max_scan_y);
    value(local.parse.lfnst_dc_only); value(local.parse.lfnst_zero_out_sig_coeff_flag);
    value(local.parse.mts_dc_only); value(local.parse.mts_zero_out_sig_coeff_flag);
    fwrite(ep.stat_coeff, sizeof(int), 3, stdout);
    fwrite(coefficients, sizeof(int), n + 2, stdout);
    value(ep.cc.low); value(ep.cc.range); value(ep.cc.bytestream - stream);
    fwrite(ep.cabac_state, sizeof(ep.cabac_state), 1, stdout);
    value(ff_vvc_tu_joint_cbcr_residual_flag(&local, mode & 1, (mode & 1) ? !!(flags & 1) : 1));
    value(ff_vvc_transform_skip_flag(&local, mode & 1));
    value(ff_vvc_cu_coded_flag(&local)); value(ff_vvc_sbt_flag(&local));
    value(ff_vvc_sbt_quad_flag(&local)); value(ff_vvc_sbt_horizontal_flag(&local)); value(ff_vvc_sbt_pos_flag(&local));
    value(ff_vvc_lfnst_idx(&local, mode & 1)); value(ff_vvc_mts_idx(&local));
    CABACContext edge = ep.cc;
    int (*const end[])(VVCLocalContext *) = { ff_vvc_end_of_slice_flag_decode, ff_vvc_end_of_tile_one_bit,
                                              ff_vvc_end_of_subset_one_bit };
    for (int i = 0; i < FF_ARRAY_ELEMS(end); i++) {
        for (int terminal = 0; terminal <= 1; terminal++) {
            ep.cc = edge;
            ep.cc.bytestream = stream + 8 + i;
            ep.cc.low = terminal ? (ep.cc.range - 1) << (CABAC_BITS + 1) : 1;
            int consumed = end[i](&local);
            value(consumed);
            value(ep.cc.low); value(ep.cc.range); value(ep.cc.bytestream - stream);
            if (consumed != (terminal ? 8 + i : 0))
                return 1;
        }
    }
    return 0;
}

int main(int argc, char **argv)
{
    local.ep = &ep; local.fc = &frame; local.sc = &slice; local.cu = &cu;
    sps.r = &params; frame.ps.sps = &sps; slice.sh.r = &header;
    int start = argc > 1 ? atoi(argv[1]) : 0, end = argc > 1 ? start + 1 : 49 * 24;
    for (int id = start; id < end; id++)
        if (trial(id)) return 1;
    return ferror(stdout);
}
