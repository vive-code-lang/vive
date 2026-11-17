/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include VVC_STOCK_CTU
#include "vive_vvc_ctu_coding.h"
#include "test_prediction.h"

static unsigned bins, trace;
static int scripted(int bin)
{
    trace = trace * 5 + bin + 1;
    return (bins >> bin) & 1;
}
int test_vcu_skip(VVCLocalContext *lc, const uint8_t *prior) { return scripted(0); }
int test_vcu_mode(VVCLocalContext *lc, int ch) { return scripted(1); }
int test_vcu_ibc(VVCLocalContext *lc, int ch) { return scripted(2); }
int test_vcu_palette(VVCLocalContext *lc) { return scripted(3); }

typedef struct Outcome { uint8_t modes[2][1024]; int mode, skip; unsigned trace; } Outcome;
static void one(Outcome *out, int checked, unsigned shape, unsigned flags)
{
    static VVCLocalContext lc;
    static VVCFrameContext fc;
    static VVCSPS sps;
    static VVCPPS pps;
    static H266RawSPS raw;
    static H266RawSliceHeader header;
    static SliceContext sc;
    static CodingUnit cu;
    int w = 4 << (shape % 6), h = 4 << (shape / 6);
    int tree = flags % 3; flags /= 3;
    int restriction = flags % 3; flags /= 3;
    int intra = flags & 1, ibc = (flags >> 1) & 1, palette = (flags >> 2) & 1;
    int hs = (flags >> 3) & 1, vs = (flags >> 4) & 1;
    memset(out,0,sizeof(*out));
    memset(out->modes,0xfa,sizeof(out->modes));
    lc.fc = &fc; lc.sc = &sc; lc.cu = &cu;
    fc.ps.sps = &sps; fc.ps.pps = &pps; sps.r = &raw; sc.sh.r = &header;
    fc.tab.cpm[0] = out->modes[0]; fc.tab.cpm[1] = out->modes[1];
    cu.x0=cu.y0=0; cu.cb_width=w; cu.cb_height=h; cu.ch_type=(tree==DUAL_TREE_CHROMA); cu.skip_flag=1;
    pps.min_cb_width = pps.min_cb_height = 32; sps.min_cb_log2_size_y=2;
    sps.hshift[CHROMA] = hs; sps.vshift[CHROMA] = vs;
    header.sh_slice_type = intra ? VVC_SLICE_TYPE_I : VVC_SLICE_TYPE_P;
    raw.sps_ibc_enabled_flag = ibc; raw.sps_palette_enabled_flag = palette;
    trace = 0;
    if (checked) {
        uint64_t m, skip;
        av_assert0(vive_vcu_test_prediction((uintptr_t)&lc,tree,restriction,w,h,intra,ibc,palette,hs,vs,&m,&skip));
        av_assert0(skip == cu.skip_flag);
        out->mode = m;
    } else out->mode = pred_mode_decode(&lc,tree,restriction);
    out->skip = cu.skip_flag; out->trace = trace;
}
int main(void)
{
    unsigned total=0;
    for (int shape=0;shape<36;shape++) for (int flags=0;flags<3*3*32;flags++)
        for (bins=0;bins<16;bins++) {
            Outcome stock, actual;
            one(&stock,0,shape,flags); one(&actual,1,shape,flags);
            if(memcmp(&stock,&actual,sizeof(stock))) {
                fprintf(stderr,"CU %d/%d/%d: mode %d/%d skip %d/%d trace %u/%u\n",shape,flags,bins,
                        stock.mode,actual.mode,stock.skip,actual.skip,stock.trace,actual.trace);
                return 1;
            }
            total++;
        }
    printf("%u coding-unit prediction decisions, consumed CABAC bin sequences and both maps matched\n",total);
    return 0;
}
