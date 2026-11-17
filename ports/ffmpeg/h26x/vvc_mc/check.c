/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavutil/cpu.h"
#include "stock_inter.inc"
#include "vvc_mc_adapter.h"

enum { PIC = 192, MARGIN = 48, PITCH = PIC + MARGIN * 2, ROW = MAX_PB_SIZE + 32 };
static VVCLocalContext lc;
static VVCFrameContext fc;
static SliceContext sc;
static CodingUnit cu;
static VVCSPS sps;
static VVCPPS pps;
static H266RawSPS rsps;
static H266RawPPS rpps;
static H266RawSliceHeader rsh;
static AVFrame planes[2];
static VVCFrame frames[2];
static VVCRefPic refs[2];
static _Alignas(64) uint8_t samples[2][3][PITCH * PITCH * 2];
static _Alignas(64) uint8_t outputs[2][ROW * ROW * 2];
static MvField motion, orig;

typedef struct Predict {
    __typeof__(&mc) raw;
    __typeof__(&mc_scaled) scaled;
    __typeof__(&mc_uni) single;
    __typeof__(&mc_uni_scaled) single_scaled;
    __typeof__(&mc_bi) pair;
    __typeof__(&mc_bi_scaled) pair_scaled;
    __typeof__(&luma_prof_uni) prof_single;
    __typeof__(&luma_prof_bi) prof_pair;
} Predict;

static void initialise(int depth)
{
    lc.fc = &fc; lc.sc = &sc; lc.cu = &cu;
    fc.ps.sps = &sps; fc.ps.pps = &pps; fc.ref = &frames[0];
    sc.sh.r = &rsh; sps.r = &rsps; pps.r = &rpps;
    pps.subpic_width[0] = pps.subpic_height[0] = pps.width = pps.height = PIC;
    pps.ref_wraparound_offset = PIC / 4;
    sps.min_cb_log2_size_y = 2; sps.pixel_shift = depth > 8;
    ff_vvc_dsp_init(&fc.vvcdsp, depth);
    ff_videodsp_init(&fc.vdsp, depth);
    for (int i = 0; i < 2; i++) {
        frames[i].frame = &planes[i]; frames[i].sps = &sps; frames[i].pps = &pps;
        refs[i].ref = &frames[i];
        PredWeightTable *t = i ? &fc.ps.ph.pwt : &sc.sh.pwt;
        t->log2_denom[0] = 3 + i; t->log2_denom[1] = 2 + i;
        for (int c = 0; c < 3; c++) {
            for (unsigned k = 0; k < PITCH * PITCH; k++) {
                int v = ((k * 13) ^ (k / PITCH * 191) ^ (i * 53 + c * 19)) & ((1 << depth) - 1);
                if (depth == 8) samples[i][c][k] = v;
                else ((uint16_t *)samples[i][c])[k] = v;
            }
            for (int list = 0; list < 2; list++)
                for (int ref = 0; ref < MAX_WEIGHTS; ref++) {
                    t->weight[list][c][ref] = 1 + 3 * c + 5 * list + ref - 2 * i;
                    t->offset[list][c][ref] = (ref % 9) - 4 + i + list;
                }
        }
        for (int z = 0; z < 16; z++) {
            cu.pu.diff_mv_x[i][z] = ((z * 3 + i) % 17) - 8;
            cu.pu.diff_mv_y[i][z] = ((z * 5 + i) % 13) - 6;
        }
    }
}

static void run(const Predict *p, uint8_t *out, int mode, int x, int y, int w, int h,
                int c, int list, int bdof, int prof, int negative)
{
    int stride = ROW << sps.pixel_shift;
    uint8_t *dst = out + 64 + (negative ? (h - 1) * stride : 0);
    int16_t *tmp = (int16_t *)(out + 64);
    stride *= negative ? -1 : 1;
    memset(lc.tmp, 0x51, sizeof(lc.tmp));
    memset(lc.tmp1, 0x62, sizeof(lc.tmp1));
    memset(lc.tmp2, 0x73, sizeof(lc.tmp2));
    memset(lc.edge_emu_buffer, 0x84, sizeof(lc.edge_emu_buffer));
    switch (mode) {
    case 0: p->raw(&lc, tmp, &frames[list], &motion.mv[list], x, y, w, h, c); break;
    case 1: p->scaled(&lc, tmp, &refs[list], &motion.mv[list], x, y, w, h, c); break;
    case 2: p->single(&lc, dst, stride, &frames[list], &motion, x, y, w, h, c); break;
    case 3: p->single_scaled(&lc, dst, stride, &refs[list], &motion, x, y, w, h, c); break;
    case 4: p->pair(&lc, dst, stride, &frames[0], &frames[1], &motion, &orig, x, y, w, h, c, bdof); break;
    case 5: p->pair_scaled(&lc, dst, stride, &refs[0], &refs[1], &motion, x, y, w, h, c); break;
    case 6: p->prof_single(&lc, dst, stride, &frames[list], &motion, x, y, w, h, prof,
                           cu.pu.diff_mv_x[list], cu.pu.diff_mv_y[list]); break;
    case 7: p->prof_pair(&lc, dst, stride, &refs[0], &refs[1], &motion, x, y, w, h); break;
    }
}

static void setup(unsigned n, unsigned bits, int mode)
{
    static const int scales[] = { 8192, 16384, 20480, 20481, 28672, 28673, 32768 };
    cu.pu.inter_affine_flag = mode >= 6 || (bits >> 4 & 1);
    cu.pu.merge_gpm_flag = bits >> 5 & 1; cu.pu.mi.hpel_if_idx = bits >> 6 & 1;
    cu.pu.dmvr_flag = bits >> 7 & 1; cu.ciip_flag = bits >> 8 & 1;
    cu.pu.cb_prof_flag[0] = bits >> 9 & 1; cu.pu.cb_prof_flag[1] = bits >> 10 & 1;
    rpps.pps_weighted_pred_flag = bits >> 11 & 1;
    rpps.pps_weighted_bipred_flag = bits >> 12 & 1;
    rpps.pps_wp_info_in_ph_flag = bits >> 13 & 1;
    rpps.pps_ref_wraparound_enabled_flag = bits >> 14 & 1;
    rsps.sps_chroma_horizontal_collocated_flag = bits >> 15 & 1;
    rsps.sps_chroma_vertical_collocated_flag = bits >> 16 & 1;
    rsh.sh_slice_type = mode == 4 || mode == 5 || mode == 7 ? VVC_SLICE_TYPE_B : n % 2;
    sps.hshift[1] = sps.hshift[2] = bits >> 17 & 1;
    sps.vshift[1] = sps.vshift[2] = sps.hshift[1] && (bits >> 18 & 1);
    motion.bcw_idx = n % 5; motion.pred_flag = PF_L0 + n % 2;
    for (int i = 0; i < 2; i++) {
        int neg = bits >> (i + 19) & 1, unit = 1 << sps.pixel_shift;
        for (int c = 0; c < 3; c++) {
            planes[i].linesize[c] = (neg ? -PITCH : PITCH) * unit;
            planes[i].data[c] = samples[i][c] + (MARGIN + (MARGIN + (neg ? PIC - 1 : 0)) * PITCH) * unit;
        }
        int dx = ((bits >> (i + 5)) & 63) - 31, dy = ((bits >> (i + 10)) & 63) - 31;
        motion.mv[i] = (Mv){ n % 5 ? dx : 0, n % 7 ? dy : 0 };
        orig.mv[i] = (Mv){ dx - 16, dy + 16 };
        motion.ref_idx[i] = (n + 2 * i) % MAX_WEIGHTS;
        refs[i].is_scaled = (n >> i) & 1;
        refs[i].scale[0] = scales[(n + i) % 7]; refs[i].scale[1] = scales[(3 * n + i) % 7];
    }
}

int main(void)
{
    static const Predict controls[] = {
        { stock_mc, stock_mc_scaled, stock_mc_uni, stock_mc_uni_scaled, stock_mc_bi,
          stock_mc_bi_scaled, stock_luma_prof_uni, stock_luma_prof_bi },
        { mc, mc_scaled, mc_uni, mc_uni_scaled, mc_bi, mc_bi_scaled, luma_prof_uni, luma_prof_bi }
    };
    unsigned cases = 0;
    av_force_cpu_flags(0);
    for (int depth = 8; depth <= 12; depth += 2) {
        initialise(depth);
        for (int mode = 0; mode < 8; mode++) {
            for (unsigned n = 0; n < 256; n++) {
                unsigned bits = n * 2654435761u;
                int c = mode >= 6 ? 0 : n % 3, list = n % 2;
                int bdof = mode == 4 && !c && (bits >> 9 & 1), prof = bits >> 10 & 1;
                setup(n, bits, mode);
                int w = mode >= 6 ? 4 : bdof ? 8 : 2 << (n % 7);
                int h = mode >= 6 ? 4 : bdof ? 8 : 4 << (n % 3);
                if ((mode == 1 || mode == 3 || mode == 5) && w > 32) w = 32;
                if (w > (PIC >> sps.hshift[c]) - 4) w = 64;
                int x = (int[]){ -1, 3, 19, (PIC >> sps.hshift[c]) - w + 1 }[n % 4];
                int y = (int[]){ 1, 17, (PIC >> sps.vshift[c]) - h + 1 }[n % 3];
                memset(outputs, 0xad, sizeof(outputs));
                for (int a = 0; a < 2; a++)
                    run(&controls[a], outputs[a], mode, x, y, w, h, c, list, bdof, prof, bits >> 24 & 1);
                if (memcmp(outputs[0], outputs[1], sizeof(outputs[0]))) {
                    fprintf(stderr, "depth %d mode %d n %u plane %d %dx%d at (%d,%d)\n", depth, mode, n, c, w, h, x, y);
                    return 1;
                }
                cases++;
            }
        }
    }
    printf("%u guarded whole-output comparisons across eight stock VVC predictors and three bit depths\n", cases);
    return 0;
}
