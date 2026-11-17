/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include VVC_STOCK_CTU
#include "vive_vvc_ctu_quant.h"

static int magnitude, negative;
int sample_abs(VVCLocalContext *lc) { return magnitude; }
int sample_sign(VVCLocalContext *lc) { return negative; }

enum { PITCH = 32, AREA = PITCH * PITCH };
typedef struct Result {
    int8_t grid[AREA];
    int status, ep_qp, first, coded, components[4];
} Result;

static void observe(unsigned seed, int checked, Result *result)
{
    static VVCFrameContext fc;
    static VVCLocalContext lc;
    static VVCSPS sps;
    static VVCPPS pps;
    static H266RawSPS rsps;
    static H266RawPPS rpps;
    static H266RawSliceHeader rsh;
    static SliceContext sc;
    static EntryPoint ep;
    static CodingUnit cu;
    static uint16_t col[] = {0, 0, 2, 2, 4};
    const int off = 6 * (seed % 9);
    memset(result,0,sizeof(*result)); memset(&cu,0,sizeof(cu));
    lc.fc = &fc; lc.sc = &sc; lc.ep = &ep; lc.cu = &cu; sc.sh.r = &rsh;
    fc.ps.sps = &sps; fc.ps.pps = &pps; sps.r = &rsps; pps.r = &rpps; fc.tab.qp[LUMA] = result->grid;
    sps.qp_bd_offset = off; sps.ctb_log2_size_y = 5; sps.min_cb_log2_size_y = 2;
    pps.ctb_to_col_bd = col; pps.min_cb_width = pps.min_cb_height = PITCH;
    cu.x0 = 32 + 4 * (seed % 9); cu.y0 = 32 + 4 * ((seed >> 4) % 9);
    cu.cb_width = 4 << (seed % 3); cu.cb_height = 4 << ((seed >> 2) % 3);
    cu.tree_type = seed % 3;
    lc.na.cand_up = !!(seed & 1); lc.na.cand_left = !!(seed & 2);
    lc.parse.cu_qg_top_left_x = seed & 4 ? cu.x0 : cu.x0 & ~31;
    lc.parse.cu_qg_top_left_y = seed & 8 ? cu.y0 : cu.y0 & ~31;
    rpps.pps_cu_qp_delta_enabled_flag = !!(seed & 16);
    ep.is_first_qg = !!(seed & 32); sc.sh.slice_qp_y = seed % (64 + off) - off;
    ep.qp_y = (seed >> 4) % (64 + off) - off;
    lc.parse.is_cu_qp_delta_coded = 0;
    rsps.sps_joint_cbcr_enabled_flag = !!(seed & 64);
    for (int i=0;i<AREA;i++) result->grid[i]=(13*i + seed) % (64 + off) - off;
    for (int j=0;j<3;j++) {
        for(int i=0;i<=63+off;i++) sps.chroma_qp_table[j][i]=(i+3*j) % (64+off)-off;
        pps.chroma_qp_offset[j]=(int)((seed+j)%25)-12;
        lc.parse.chroma_qp_offset[j]=(int)((seed/3+j)%25)-12;
    }
    rsh.sh_cb_qp_offset=(int)((seed/7)%25)-12;
    rsh.sh_cr_qp_offset=(int)((seed/5)%25)-12;
    rsh.sh_joint_cbcr_qp_offset=(int)((seed/11)%25)-12;
    magnitude = seed % 65; negative = !!(seed & 128);
    int delta = !!(seed & 256);
    if (checked) {
        uint64_t status;
        av_assert0(vive_vvc_ctu_luma_qp((uintptr_t)&lc,cu.x0,cu.y0,delta,(uint64_t)AVERROR_INVALIDDATA,&status));
        result->status=(int)(int64_t)status;
        if (!result->status) av_assert0(vive_vvc_ctu_chroma_qp((uintptr_t)&lc));
    } else {
        result->status=set_qp_y(&lc,cu.x0,cu.y0,delta);
        if (!result->status) set_qp_c(&lc);
    }
    result->ep_qp=ep.qp_y; result->first=ep.is_first_qg; result->coded=lc.parse.is_cu_qp_delta_coded;
    for(int i=0;i<4;i++) result->components[i]=cu.qp[i];
}

int main(void)
{
    int refusals=0;
    for(unsigned i=0;i<32768;i++) {
        Result ref, actual;
        observe(i,0,&ref); observe(i,1,&actual);
        if (memcmp(&ref,&actual,sizeof(ref))) {
            fprintf(stderr,"quant case %u: %d/%d, luma %d/%d\n",i,ref.status,actual.status,ref.ep_qp,actual.ep_qp);
            return 1;
        }
        refusals += ref.status != 0;
    }
    printf("32768 signed QP updates and all component and grid side effects matched, including %d refusals\n",refusals);
    return 0;
}
