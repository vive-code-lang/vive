/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Build against stock's configured headers. Its static CTB function is the oracle. */
#include <stdio.h>
#include "libavcodec/hevc/filter.c"
#define ff_hevc_set_qPy checked_set_qp
#define deblocking_filter_CTB checked_ctb
#include "hevc_deblock_control_adapter.h"
#undef ff_hevc_set_qPy
#undef deblocking_filter_CTB

enum { W = 96, H = 80, PITCH = 2 * W + 48 };
static uint8_t planes[3][H * PITCH], hb[25 * 21], vb[25 * 21], pcm[25 * 21];
static int8_t qp[13 * 11];
static DBParams offsets[30];
static AVFrame pixels;
static HEVCSPS sps;
static HEVCPPS pps;
static HEVCContext decoder;
static HEVCLocalContext local;
static HEVCLayerContext layer;
static HEVCFrame frame;

typedef struct Event { int view, tag, offset, beta, tc0, tc1, p, q; } Event;
static Event events[2][1024];
static int active, count[2];

static void edge(int tag, uint8_t *addr, int beta, const int32_t *tc,
                 const uint8_t *p, const uint8_t *q)
{
    size_t offset = (uintptr_t)addr - (uintptr_t)planes;
    events[active][count[active]++] = (Event){ offset / sizeof(*planes), tag, offset % sizeof(*planes),
        beta, tc[0], tc[1], p[0] | (p[1] << 8), q[0] | (q[1] << 8) };
}

#define STUB_LUMA(N) static void l##N(uint8_t *a, ptrdiff_t s, int b, const int32_t *t, \
                             const uint8_t *p, const uint8_t *q) { edge(N, a, b, t, p, q); }
#define STUB_CHROMA(N) static void c##N(uint8_t *a, ptrdiff_t s, const int32_t *t, \
                             const uint8_t *p, const uint8_t *q) { edge(N, a, 0, t, p, q); }
STUB_LUMA(0) STUB_LUMA(1) STUB_LUMA(2) STUB_LUMA(3)
STUB_CHROMA(4) STUB_CHROMA(5) STUB_CHROMA(6) STUB_CHROMA(7)

int main(void)
{
    uint32_t random = 0x4051adcd;
    unsigned ctb_cases = 0, qp_cases = 0, all_edges = 0;
    decoder.cur_frame = &frame; frame.f = &pixels; pps.sps = &sps; local.parent = &decoder;
    decoder.hevcdsp = (HEVCDSPContext){
        .hevc_v_loop_filter_luma = l0, .hevc_h_loop_filter_luma = l1,
        .hevc_v_loop_filter_luma_c = l2, .hevc_h_loop_filter_luma_c = l3,
        .hevc_v_loop_filter_chroma = c4, .hevc_h_loop_filter_chroma = c5,
        .hevc_v_loop_filter_chroma_c = c6, .hevc_h_loop_filter_chroma_c = c7,
    };
    sps.width = W; sps.height = H; sps.log2_min_cb_size = 3; sps.log2_min_pu_size = 2;
    sps.min_cb_width = W / 8; sps.min_pu_width = W / 4; sps.min_pu_height = H / 4;
    layer.bs_width = W / 4 + 1; layer.bs_height = H / 4 + 1;
    layer.qp_y_tab = qp; layer.is_pcm = pcm; layer.horizontal_bs = hb;
    layer.vertical_bs = vb; layer.deblock = offsets;
    for (int i = 0; i < sizeof(qp); i++)
        qp[i] = (i * 43) % 76 - 24;
    for (int i = 0; i < 30; i++)
        offsets[i] = (DBParams){ .tc_offset = 2 * (i % 11 - 5), .beta_offset = 2 * (i % 9 - 4) };
    for (int i = 0; i < sizeof(hb); i++) {
        random = random * 1664525 + 1013904223;
        hb[i] = (random >> 16) % 3; vb[i] = (random >> 20) % 3; pcm[i] = (random >> 23) % 3;
    }
    for (int log = 4; log <= 6; log++)
    for (int fmt = 0; fmt < 4; fmt++)
    for (int opts = 0; opts < 8; opts++) {
        int size = 1 << log, negative = opts & 1;
        sps.log2_ctb_size = log; sps.ctb_width = (W + size - 1) >> log;
        sps.pixel_shift = opts >> 2; sps.chroma_format_idc = fmt;
        sps.pcm_enabled = sps.pcm_loop_filter_disabled = (opts >> 1) & 1;
        pps.transquant_bypass_enable_flag = opts == 5;
        pps.cb_qp_offset = 12; pps.cr_qp_offset = -11;
        for (int c = 0; c < 3; c++) {
            sps.hshift[c] = c && (fmt == 1 || fmt == 2); sps.vshift[c] = c && fmt == 1;
            pixels.data[c] = planes[c] + (negative ? (H - 1) * PITCH : 0);
            pixels.linesize[c] = negative ? -PITCH : PITCH;
        }
        for (int y = 0; y < H; y += size)
        for (int x = 0; x < W; x += size) {
            memset(count, 0, sizeof(count));
            active = 0; deblocking_filter_CTB(&decoder, &layer, &pps, &sps, x, y);
            active = 1; checked_ctb(&decoder, &layer, &pps, &sps, x, y);
            if (count[0] != count[1] || memcmp(events[0], events[1], count[0] * sizeof(Event))) {
                fprintf(stderr, "CTB (%d,%d) log=%d chroma=%d options=%d calls=%d/%d\n",
                        x, y, log, fmt, opts, count[0], count[1]);
                return 1;
            }
            ctb_cases++; all_edges += count[0];
        }
        sps.qp_bd_offset = 6 * (opts & 3);
        for (int depth = 0; depth <= log - 3; depth++)
        for (int first = 0; first < 2; first++)
        for (int coded = 0; coded < 2; coded++)
        for (int y = 0; y < H; y += 8)
        for (int x = 0; x < W; x += 8) {
            pps.diff_cu_qp_delta_depth = depth;
            decoder.sh.slice_qp = x % 29 - 9; local.qPy_pred = y % 25 - 6;
            local.tu.cu_qp_delta = (x / 8 + y / 8) % 9 - 4;
            local.tu.is_cu_qp_delta_coded = coded; local.first_qp_group = first;
            ff_hevc_set_qPy(&local, &layer, &pps, x, y, 3);
            int stock_qp = local.qp_y, stock_first = local.first_qp_group;
            local.first_qp_group = first;
            checked_set_qp(&local, &layer, &pps, x, y, 3);
            if (stock_qp != local.qp_y || stock_first != local.first_qp_group) {
                fprintf(stderr, "QP (%d,%d) expected %d/%d, got %d/%d\n",
                        x,y,stock_qp,stock_first,local.qp_y,local.first_qp_group);
                return 1;
            }
            qp_cases++;
        }
    }
    printf("%u CTBs, %u ordered DSP calls, %u QP predictions matched pinned FFmpeg\n",
           ctb_cases, all_edges, qp_cases);
    return 0;
}
