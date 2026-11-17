/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "config.h"
#include "libavcodec/hevc/hevcdec.h"
#include "libavutil/avassert.h"

typedef struct Action { int op, x, y; } Action;
static Action trace[2][24];
static int side, count[2];
static void record(int op, int x, int y) { trace[side][count[side]++] = (Action){ op, x, y }; }

#define deblocking_filter_CTB(s,l,pps,sps,x,y) record(1,x,y)
#define sao_filter_CTB(lc,l,s,pps,sps,x,y) record(2,x,y)
#define ff_progress_frame_report(frame,y) record(3,0,y)
#define ff_hevc_hls_filter stock_one
#define ff_hevc_hls_filters stock_neighbors
#include "stock_schedule.inc"
#undef ff_hevc_hls_filter
#undef ff_hevc_hls_filters

#define ff_hevc_hls_filter surface_one
#define ff_hevc_hls_filters surface_neighbors
void surface_one(HEVCLocalContext *, const HEVCLayerContext *, const HEVCPPS *, int, int, int);
#include "hevc_filter_schedule_adapter.h"

int main(void)
{
    static HEVCContext decoder;
    static HEVCLocalContext local;
    static HEVCLayerContext layer;
    static AVCodecContext codec;
    static HEVCSPS sps;
    static HEVCPPS pps;
    const int geometry[][2] = { {8,8}, {32,32}, {80,48}, {88,72} };
    const enum AVDiscard discard[] = { AVDISCARD_NONE, AVDISCARD_DEFAULT, AVDISCARD_NONREF,
                                       AVDISCARD_BIDIR, AVDISCARD_NONINTRA, AVDISCARD_NONKEY, AVDISCARD_ALL };
    unsigned cases = 0, calls = 0;
    decoder.avctx = &codec; local.parent = &decoder; pps.sps = &sps;
    for (int g = 0; g < 4; g++)
    for (int block = 16; block <= 64; block *= 2)
    for (int y = 0; y < geometry[g][1]; y += block)
    for (int x = 0; x < geometry[g][0]; x += block)
    for (int sao = 0; sao <= 1; sao++)
    for (int threads = 0; threads <= 1; threads++)
    for (unsigned d = 0; d < sizeof(discard) / sizeof(*discard); d++)
    for (int slice = 0; slice < 3; slice++)
    for (int nal = 0; nal < 64; nal++)
    for (int neighbors = 0; neighbors <= 1; neighbors++) {
        sps.width = geometry[g][0]; sps.height = geometry[g][1]; sps.sao_enabled = sao;
        codec.skip_loop_filter = discard[d]; codec.active_thread_type = threads ? FF_THREAD_FRAME : 0;
        decoder.nal_unit_type = nal; decoder.sh.slice_type = slice;
        count[0] = count[1] = 0;
        side = 0; (neighbors ? stock_neighbors : stock_one)(&local,&layer,&pps,x,y,block);
        side = 1; (neighbors ? surface_neighbors : surface_one)(&local,&layer,&pps,x,y,block);
        if (count[0] != count[1] || memcmp(trace[0], trace[1], count[0] * sizeof(Action))) {
            fprintf(stderr, "filter schedule (%dx%d) at (%d,%d) block=%d SAO=%d thread=%d discard=%d slice=%d NAL=%d neighbors=%d\n",
                    sps.width,sps.height,x,y,block,sao,threads,discard[d],slice,nal,neighbors);
            return 1;
        }
        cases++; calls += count[0];
    }
    printf("%u filter schedules and %u ordered deblock, SAO and progress callbacks matched\n", cases, calls);
    return 0;
}
