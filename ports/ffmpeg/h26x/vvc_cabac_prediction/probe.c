/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavcodec/vvc/cabac.h"
#include "libavutil/mem.h"

static uint32_t random_word(uint32_t *s)
{
    *s = *s * UINT32_C(1664525) + UINT32_C(1013904223);
    return *s;
}

static void sample(EntryPoint *ep, VVCCabacState *before, const char *name, int a, int b)
{
    printf("%s %d,%d %d %d %td", name, a, b, ep->cc.range, ep->cc.low,
           ep->cc.bytestream - ep->cc.bytestream_start);
    for (int i = 0; i < VVC_CONTEXTS; i++) {
        VVCCabacState *now = &ep->cabac_state[i];
        if (!memcmp(now, &before[i], sizeof(*now))) continue;
        printf(" %d:%u,%u,%u,%u", i, now->state[0], now->state[1], now->shift[0], now->shift[1]);
        before[i] = *now;
    }
    putchar('\n');
}

int main(void)
{
    static VVCLocalContext lc;
    static VVCFrameContext fc;
    static VVCPPS pps;
    static VVCSPS sps;
    static CodingUnit cu;
    EntryPoint ep = {0};
    VVCCabacState previous[VVC_CONTEXTS];
    uint8_t modes[2][32 * 32], flags[32 * 32], merge[32 * 32], affine[32 * 32];
    _Alignas(32) uint8_t bytes[1024 + AV_INPUT_BUFFER_PADDING_SIZE];
    lc.fc = &fc; lc.ep = &ep; lc.cu = &cu;
    fc.ps.sps = &sps; fc.ps.pps = &pps;
    fc.tab.cpm[0] = modes[0]; fc.tab.cpm[1] = modes[1];
    fc.tab.msf = merge; fc.tab.iaf = affine;
    sps.ctb_log2_size_y = 6;
    sps.min_cb_log2_size_y = 2;
    pps.min_cb_width = 32;
    for (unsigned seed = 0; seed < 512; seed++) {
        uint32_t state = seed * UINT32_C(136067791) + 29;
        for (unsigned i = 0; i < sizeof(bytes); i++) bytes[i] = random_word(&state) >> 24;
        bytes[0] %= 254;
        if (ff_init_cabac_decoder(&ep.cc, bytes, 1024) < 0) return 1;
        for (unsigned i = 0; i < VVC_CONTEXTS; i++) {
            VVCCabacState *v = &ep.cabac_state[i];
            unsigned pre = 1 + random_word(&state) % 127;
            v->state[0] = pre << 3; v->state[1] = pre << 7;
            v->shift[0] = 2 + (random_word(&state) >> 30);
            v->shift[1] = v->shift[0] + 3 + (random_word(&state) >> 30);
        }
        memcpy(previous, ep.cabac_state, sizeof(previous));
        for (unsigned i = 0; i < sizeof(flags); i++) {
            uint32_t v = random_word(&state);
            modes[0][i] = v % 5;
            modes[1][i] = (v >> 8) % 5;
            /* Skip flags are single-bit; MIP also consumes a low bit from
             * entries carrying independently populated high bits. */
            flags[i] = (v >> 16) & 1;
            merge[i] = (v >> 18) & 1;
            affine[i] = (v >> 20) & 1;
        }
        lc.ctb_left_flag = seed & 1;
        lc.ctb_up_flag = (seed >> 1) & 1;
        cu.x0 = 64 + 4 * ((seed >> 2) & 3);
        cu.y0 = 64 + 4 * ((seed >> 4) & 3);
        cu.cb_width = 4 << ((seed >> 1) % 6);
        cu.cb_height = 4 << ((seed >> 3) % 6);
        cu.tree_type = seed % 3;
        cu.pred_mode = (seed / 3) % 5;
        sps.max_num_ibc_merge_cand = 1 + seed % 6;
        sps.max_num_merge_cand = 1 + (seed / 7) % 6;
        sps.max_num_gpm_merge_cand = 2 + (seed / 6) % 5;
        unsigned chroma = seed & 1, split = seed % 3, maximum = seed % 65;
        printf("seed %u\n", seed);
#define BIN(fn, ...) sample(&ep, previous, #fn, ff_vvc_##fn(__VA_ARGS__), 0)
        BIN(pred_mode_flag, &lc, chroma);
        BIN(pred_mode_plt_flag, &lc);
        BIN(intra_bdpcm_luma_flag, &lc);
        BIN(intra_bdpcm_luma_dir_flag, &lc);
        BIN(intra_bdpcm_chroma_flag, &lc);
        BIN(intra_bdpcm_chroma_dir_flag, &lc);
        BIN(cu_skip_flag, &lc, flags);
        BIN(pred_mode_ibc_flag, &lc, chroma);
        BIN(intra_mip_flag, &lc, modes[0]);
        BIN(intra_mip_mode, &lc);
        BIN(intra_mip_transposed_flag, &lc);
        BIN(intra_luma_ref_idx, &lc);
        BIN(intra_subpartitions_mode_flag, &lc);
        BIN(isp_split_type, &lc, split);
        BIN(intra_luma_mpm_flag, &lc);
        BIN(intra_luma_not_planar_flag, &lc, split);
        BIN(intra_luma_mpm_idx, &lc);
        BIN(intra_luma_mpm_remainder, &lc);
        BIN(cclm_mode_flag, &lc);
        BIN(cclm_mode_idx, &lc);
        BIN(intra_chroma_pred_mode, &lc);
        BIN(palette_predictor_run, &lc, maximum);
        BIN(num_signalled_palette_entries, &lc, maximum);
        BIN(new_palette_entries, &lc, 8 + seed % 9);
        BIN(palette_escape_val_present_flag, &lc);
        BIN(palette_transpose_flag, &lc);
        BIN(run_copy_flag, &lc, seed % 2, -1, seed % 9);
        BIN(copy_above_palette_indices_flag, &lc);
        BIN(palette_idx_idc, &lc, maximum, maximum && (seed & 1));
        BIN(palette_escape_val, &lc, (1 << (8 + seed % 9)) - 1);
        BIN(general_merge_flag, &lc);
        BIN(merge_subblock_flag, &lc);
        BIN(merge_subblock_idx, &lc, 2 + seed % 5);
        BIN(regular_merge_flag, &lc, seed % 2);
        BIN(mmvd_merge_flag, &lc);
        BIN(mmvd_cand_flag, &lc);
        Mv offset;
        ff_vvc_mmvd_offset_coding(&lc, &offset, seed % 2);
        sample(&ep, previous, "mmvd_offset_coding", offset.x, offset.y);
        BIN(merge_idx, &lc);
        BIN(merge_gpm_partition_idx, &lc);
        BIN(merge_gpm_idx, &lc, seed % 2);
        BIN(ciip_flag, &lc);
        BIN(pred_flag, &lc, seed % 2);
        BIN(inter_affine_flag, &lc);
        BIN(cu_affine_type_flag, &lc);
        BIN(sym_mvd_flag, &lc);
        BIN(ref_idx_lx, &lc, seed % 16);
        BIN(abs_mvd_greater0_flag, &lc);
        BIN(abs_mvd_greater1_flag, &lc);
        BIN(abs_mvd_minus2, &lc);
        BIN(mvd_sign_flag, &lc);
        BIN(mvp_lx_flag, &lc);
        BIN(amvr_shift, &lc, seed & 1, cu.pred_mode, (seed >> 2) & 1);
        BIN(bcw_idx, &lc, seed & 1);
        if (cu.tree_type != DUAL_TREE_CHROMA) {
            fc.ps.pps = NULL;
            BIN(merge_idx, &lc);
            fc.ps.pps = &pps;
        }
        if (seed < 2) {
            /* Start just below the upper end of a normalized interval. One
             * stream forces the maximum prefix; the other ends at its first bin. */
            memset(bytes, seed ? 0 : 0xff, sizeof(bytes));
            ep.cc.range = 256;
            ep.cc.low = seed ? 1 : (ep.cc.range << (CABAC_BITS + 1)) - 1;
            BIN(abs_mvd_minus2, &lc);
            BIN(palette_predictor_run, &lc, -1);
            BIN(palette_escape_val, &lc, 0);
        }
#undef BIN
    }
    return ferror(stdout);
}
