/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "config.h"
#include "libavutil/avassert.h"
#include "libavcodec/hevc/hevcdec.h"
#include "hevc_deblock_control.h"

/* Link the pinned stock libavcodec entry and the local Surface adapter in
 * the same client. Both receive the exact same FFmpeg objects. */
#define ff_hevc_deblocking_boundary_strengths checked_strengths
#include "strength_adapter.h"
#undef ff_hevc_deblocking_boundary_strengths

enum { W = 128, H = 96, FIELDS = (W/4)*(H/4), STRENGTHS = (W/4+1)*(H/4+1),
       CTBS = (W/32)*(H/32) };
static HEVCContext codec;
static HEVCLocalContext local;
static HEVCLayerContext layer;
static HEVCFrame frame;
static HEVCSPS sps;
static HEVCPPS pps;
static MvField fields[FIELDS];
static uint8_t cbf[FIELDS], output[2][2][STRENGTHS];
static RefPicListTab tables[CTBS], *lists[CTBS];
static int addresses[CTBS];

static void prediction(int family, int shift)
{
    for (int i = 0; i < CTBS; i++) {
        addresses[i] = CTBS - i - 1;
        lists[i] = &tables[i];
        for (int k = 0; k < 2; k++)
            for (int r = 0; r < 4; r++)
                tables[i].refPicList[k].list[r] =
                    family == 5 ? -7 : (r + (family == 2 ? 0 : k) + (i & 1)) % 3;
    }
    for (int i = 0; i < FIELDS; i++) {
        int x = i % (W >> shift), y = i / (W >> shift), parity = (x + y) & 1;
        fields[i].pred_flag = family == 0 ? PF_INTRA : family == 1 ? PF_L0 :
                              family == 2 ? 1 + parity : family == 6 ? 1 + ((x+y) % 3) : PF_BI;
        for (int k = 0; k < 2; k++) {
            int direction = family == 4 || family == 5 ? k ^ parity : k;
            fields[i].ref_idx[k] = family > 4 ? 0 : direction;
            fields[i].mv[k].x = (x % 4) * (family == 3 ? 4 : 2) + 31 * direction - 18;
            fields[i].mv[k].y = 32760 - 3 * (y % 3) - direction;
        }
        cbf[i] = family == 7 ? i % 3 == 0 : 0;
    }
}

int main(void)
{
    const int starts[][2] = {{0,0}, {4,4}, {8,8}, {32,8}, {8,32}, {32,32}, {64,64}, {96,64}};
    unsigned cases = 0, hits[3] = {0};
    codec.cur_frame = &frame;
    local.parent = &codec;
    frame.tab_mvf = fields;
    frame.refPicList = tables[0].refPicList;
    frame.rpl_tab = lists;
    frame.pps = &pps;
    pps.sps = &sps;
    pps.ctb_addr_rs_to_ts = addresses;
    sps.log2_ctb_size = 5;
    sps.ctb_width = W / 32;
    layer.cbf_luma = cbf;
    layer.bs_width = W / 4 + 1;
    layer.bs_height = H / 4 + 1;
    for (int pu = 2; pu <= 3; pu++)
    for (int tu = 2; tu <= 3; tu++)
    for (int family = 0; family < 8; family++) {
        prediction(family, pu);
        sps.log2_min_pu_size = pu;
        sps.log2_min_tb_size = tu;
        sps.min_pu_width = W >> pu;
        sps.min_tb_width = W >> tu;
        sps.min_tb_height = H >> tu;
        for (int flags = 0; flags < 16; flags++)
        for (int rules = 0; rules < 4; rules++)
        for (int origin = 0; origin < 8; origin++)
        for (int log = 2; log <= 5; log++) {
            int x = starts[origin][0], y = starts[origin][1];
            local.boundary_flags = flags;
            pps.loop_filter_across_tiles_enabled_flag = rules & 1;
            codec.sh.slice_loop_filter_across_slices_enabled_flag = rules >> 1;
            memset(output, 0x91, sizeof(output));
            layer.horizontal_bs = output[0][0];
            layer.vertical_bs = output[0][1];
            ff_hevc_deblocking_boundary_strengths(&local, &layer, &pps, x, y, log);
            layer.horizontal_bs = output[1][0];
            layer.vertical_bs = output[1][1];
            checked_strengths(&local, &layer, &pps, x, y, log);
            if (memcmp(output[0], output[1], sizeof(output[0]))) {
                fprintf(stderr, "strength mismatch pu=%d tu=%d family=%d flags=%d rules=%d at=(%d,%d) log=%d\n",
                        pu, tu, family, flags, rules, x, y, log);
                return 1;
            }
            for (int direction = 0; direction < 2; direction++)
                for (int i = 0; i < STRENGTHS; i++)
                    if (output[0][direction][i] <= 2)
                        hits[output[0][direction][i]]++;
            cases++;
        }
    }
    printf("%u stock boundary-map comparisons; strength 0/1/2 writes %u/%u/%u\n",
           cases, hits[0], hits[1], hits[2]);
    return 0;
}
