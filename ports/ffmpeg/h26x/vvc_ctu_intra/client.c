/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include VVC_STOCK_CTU
#include "vive_vvc_ctu_intra.h"

static int selected, index_value, remainder_value, lfnst_bin, mts_bin, reads;
int script_mpm(VVCLocalContext *lc) { return selected; }
int script_planar(VVCLocalContext *lc, int isp) { return 1; }
int script_index(VVCLocalContext *lc) { return index_value; }
int script_remainder(VVCLocalContext *lc) { return remainder_value; }
int script_lfnst(VVCLocalContext *lc, int dual) { reads = reads*5+dual+1; return lfnst_bin; }
int script_mts(VVCLocalContext *lc) { reads = reads*5+3; return mts_bin; }

static VVCLocalContext lc;
static VVCFrameContext fc;
static VVCSPS sps;
static VVCPPS pps;
static H266RawSPS raw;
static CodingUnit cu;
static uint8_t pred[64], mip[64], angle[64];
static TransformUnit units[3];

int main(void)
{
    lc.fc=&fc; lc.cu=&cu; fc.ps.sps=&sps; fc.ps.pps=&pps; sps.r=&raw;
    sps.min_cb_log2_size_y=2; sps.ctb_log2_size_y=6; pps.min_cb_width=8;
    cu.x0=cu.y0=8; cu.cb_width=cu.cb_height=8;
    fc.tab.cpm[0]=pred; fc.tab.imf=mip; fc.tab.ipm=angle;
    memset(pred,MODE_INTRA,sizeof(pred));
    unsigned angular=0, chroma=0, transforms=0;
    for(int a=0;a<=66;a++) for(int b=0;b<=66;b++) {
        angle[1+3*8]=a; angle[3+1*8]=b;
        for(int i=0;i<66;i++) {
            selected=i<5; index_value=selected?i:0; remainder_value=selected?0:i-5;
            int want=luma_intra_pred_mode(&lc,0);
            uint64_t got;
            if (!vive_vvc_ctu_luma_candidate(a,b,selected,index_value,remainder_value,&got) || got!=want) {
                fprintf(stderr,"luma %d/%d code %d: %llu vs %d\n",a,b,i,(unsigned long long)got,want);
                return 1;
            }
            angular++;
        }
    }
    const int origin=2+2*8, center=3+3*8;
    for(int format=1;format<=3;format++) for(int tree=0;tree<3;tree++) for(int y=0;y<=66;y++)
        for(int bits=0;bits<32;bits++) for(int signalled=0;signalled<=4;signalled++) {
            raw.sps_chroma_format_idc=format;
            cu.tree_type=tree; cu.act_enabled_flag=bits&1;
            mip[origin]=(bits>>1)&1; mip[center]=(bits>>2)&1;
            pred[center]=(bits>>3)%5; angle[origin]=(3*y+1)%67; angle[center]=y;
            if (!tree && format==3 && mip[origin] && (cu.act_enabled_flag || signalled==4)) continue;
            int cc=(bits>>4)&1, id=y%3;
            uint64_t got;
            derive_chroma_intra_pred_mode(&lc,cc,id,signalled);
            if (!vive_vvc_ctu_chroma_mode(format,tree,cu.act_enabled_flag,mip[origin],mip[center],
                                         pred[center],y,cc,id,signalled,&got) ||
                (int)(int64_t)got != cu.intra_pred_mode_c) return 1;
            chroma++;
        }
    cu.tus.head=units;
    for(unsigned n=0;n<32768;n++) {
        cu.cb_width=4<<(n%6); cu.cb_height=4<<((n/6)%6); cu.tree_type=(n/7)%3;
        sps.hshift[1]=n&1; sps.vshift[1]=(n>>1)&1; sps.max_tb_size_y=16<<((n/9)%3);
        cu.pred_mode=(n/11)%2; cu.isp_split_type=(n/17)%3; cu.num_intra_subpartitions=1<<((n/19)%3);
        raw.sps_lfnst_enabled_flag=!!(n&2); cu.intra_mip_flag=!!(n&8); cu.sbt_flag=!!(n&16);
        lc.parse.lfnst_dc_only=!!(n&32); lc.parse.lfnst_zero_out_sig_coeff_flag=!!(n&64);
        lc.parse.mts_zero_out_sig_coeff_flag=!!(n&128); lc.parse.mts_dc_only=!!(n&256);
        raw.sps_explicit_mts_intra_enabled_flag=!!(n&512); raw.sps_explicit_mts_inter_enabled_flag=!!(n&1024);
        for(int k=0;k<3;k++) {
            units[k].next=k+1<3?units+k+1:NULL; units[k].nb_tbs=3;
            for(int c=0;c<3;c++){
                units[k].tbs[c].c_idx=c; units[k].coded_flag[c]=(n>>(c+k))&1;
                units[k].tbs[c].ts=(n/(c+k+1))%11==0;
            }
        }
        lfnst_bin=(n/13)%3; mts_bin=(n/17)%5; reads=0;
        int expected=lfnst_idx_decode(&lc); cu.lfnst_idx=expected;
        int m=mts_idx_decode(&lc), r=reads;
        uint8_t apply[3]; memcpy(apply,cu.apply_lfnst_flag,sizeof(apply));
        memset(cu.apply_lfnst_flag,0xfa,sizeof(cu.apply_lfnst_flag)); reads=0;
        uint64_t lfnst, mts;
        if (!vive_vvc_ctu_lfnst((uintptr_t)&lc,&lfnst) || lfnst!=expected ||
            memcmp(cu.apply_lfnst_flag,apply,sizeof(apply))) return 1;
        cu.lfnst_idx=lfnst;
        if (!vive_vvc_ctu_mts((uintptr_t)&lc,&mts) || mts!=m || reads!=r) return 1;
        transforms++;
    }
    printf("%u luma, %u chroma and %u LFNST/MTS selections matched pinned callbacks\n",angular,chroma,transforms);
    return 0;
}
