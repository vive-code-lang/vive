/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Compile the actual pinned static split and mode procedures in this TU. */
#include <stdio.h>
#include VVC_STOCK_CTU
#include "vive_vvc_ctu.h"

static uint32_t rng = 0xa3b19535U;
static unsigned word(void)
{
    rng ^= rng << 13;
    rng ^= rng >> 17;
    return rng ^= rng << 5;
}

static int split_cases(void)
{
    static VVCFrameContext fc;
    static VVCLocalContext lc;
    static VVCSPS sps;
    static VVCPPS pps;
    static SliceContext sc;
    lc.fc = &fc;
    lc.sc = &sc;
    fc.ps.sps = &sps;
    fc.ps.pps = &pps;
    for (unsigned i = 0; i < 220000; i++) {
        int w = 4 << (word() % 6), h = 4 << (word() % 6);
        int x = 4 * (word() % 32), y = 4 * (word() % 32);
        int tree = word() % 3, mode = word() % 3, ch = tree == DUAL_TREE_CHROMA;
        int depth = word() % 5, offset = word() % 3, prior = word() % 6, part = word() % 4;
        int min_cb = sps.min_cb_size_y = 4 << (word() % 3);
        int min_qt = sc.sh.min_qt_size[ch] = 4 << (word() % 5);
        int max_bt = sc.sh.max_bt_size[ch] = 4 << (word() % 6);
        int max_tt = sc.sh.max_tt_size[ch] = 4 << (word() % 6);
        int max_mt = sc.sh.max_mtt_depth[ch] = word() % 5;
        sps.hshift[1] = word() & 1;
        sps.vshift[1] = word() & 1;
        pps.width = x + 4 + 4 * (word() % 35);
        pps.height = y + 4 + 4 * (word() % 35);
        VVCAllowedSplit a;
        uint64_t got;
        can_split(&lc,x,y,w,h,depth,offset,part,prior,tree,mode,&a);
        unsigned want = a.tth | a.bth << 1 | a.ttv << 2 | a.btv << 3 | a.qt << 4;
        if (!vive_vvc_ctu_splits(x,y,w,h,depth,offset,part,prior,tree,mode,pps.width,pps.height,
                                min_cb,min_qt,max_bt,max_tt,max_mt,sps.hshift[1],sps.vshift[1],&got) || got != want) {
            fprintf(stderr, "split %u at %d %d %dx%d: %u vs %llu\n", i,x,y,w,h,want,(unsigned long long)got);
            return 1;
        }
    }
    puts("220000 split-eligibility masks matched pinned can_split");
    return 0;
}

static int mode_cases(void)
{
    static VVCFrameContext fc;
    static VVCLocalContext lc;
    static VVCSPS sps;
    static H266RawSPS raw;
    static SliceContext sc;
    static H266RawSliceHeader slice;
    lc.fc = &fc;
    lc.sc = &sc;
    sc.sh.r = &slice;
    fc.ps.sps = &sps;
    sps.r = &raw;
    int count = 0;
    for (int intra = 0; intra < 2; intra++) for (int dual = 0; dual < 2; dual++)
        for (int format = 0; format <= 3; format++) for (int mode = 0; mode < 3; mode++)
            for (int w = 4; w <= 128; w *= 2) for (int h = 4; h <= 128; h *= 2)
                for (int split = 1; split <= 5; split++) {
                    slice.sh_slice_type = intra ? VVC_SLICE_TYPE_I : VVC_SLICE_TYPE_P;
                    raw.sps_chroma_format_idc = format;
                    raw.sps_qtbtt_dual_tree_intra_flag = dual;
                    uint64_t got;
                    int want = derive_mode_type_condition(&lc,split,w,h,mode);
                    if (!vive_vvc_ctu_mode_rule(split,w,h,mode,intra,dual,format,&got) || got != want)
                        return 1;
                    count++;
                }
    printf("%d mode derivations matched pinned derive_mode_type_condition\n",count);
    return 0;
}

int main(void)
{
    return split_cases() || mode_cases();
}
