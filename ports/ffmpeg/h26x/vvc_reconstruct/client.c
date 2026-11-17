/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavutil/frame.h"
#include "libavcodec/vvc/intra.h"
#include "libavcodec/vvc/inter.h"

__typeof__(ff_vvc_decode_neighbour) observe_neighbours;
__typeof__(ff_vvc_set_neighbour_available) observe_available;
__typeof__(ff_vvc_predict_ciip) observe_ciip;
__typeof__(ff_vvc_ctu_free_cus) observe_free;
__typeof__(ff_vvc_reconstruct) stock_reconstruct;
__typeof__(ff_vvc_palette_derive_scale) stock_palette_scale;
enum { PITCH = 144, ROWS = 112, SIZE = PITCH * ROWS };
typedef struct Event { int kind, x, y, width, height, channel; } Event;
typedef struct Output {
    uint8_t pixels[3][SIZE], ring[3][SIZE];
    ReconstructedArea areas[2][MAX_PARTS_IN_CTU];
    int counts[2], vpdu[2], status;
    Event events[128];
    unsigned num_events;
} Output;

static Output *out;
static VVCFrameContext fc;
static VVCLocalContext lc;
static VVCSPS sps;
static H266RawSPS raw;
static SliceContext sc;
static H266RawSliceHeader slice;
static AVFrame frame;
static CodingUnit cu[3], *first;
static TransformUnit tus[3][4], *excess;
static uint8_t picture[SIZE], reference[SIZE];
static int palette[3][256];

static void event(int kind, int x, int y, int w, int h, int c)
{
    av_assert0(out->num_events < FF_ARRAY_ELEMS(out->events));
    out->events[out->num_events++] = (Event){kind, x, y, w, h, c};
}

void observe_neighbours(VVCLocalContext *lc, int x, int y, int rx, int ry, int rs)
{ event(0, x, y, rx, ry, rs); }
void observe_available(VVCLocalContext *lc, int x, int y, int w, int h)
{ event(1, x, y, w, h, 0); }
static void plane(const VVCLocalContext *lc, int x, int y, int w, int h, int c)
{ event(2, x, y, w, h, c); }
static void cclm(const VVCLocalContext *lc, int x, int y, int w, int h)
{ event(3, x, y, w, h, 0); }
void observe_ciip(VVCLocalContext *lc)
{ event(4, lc->cu->x0, lc->cu->y0, 0, 0, 0); }
void observe_free(CodingUnit **head)
{ event(5, 0, 0, 0, 0, 0); *head = NULL; }

static void frame_context(Output *result, int sample)
{
    const int format = sample & 3, negative = sample & 16;
    out = result;
    memset(out, 0, sizeof(*out));
    memset(lc.ras, 0, sizeof(lc.ras));
    lc.fc = &fc; lc.sc = &sc; sc.sh.r = &slice;
    fc.ps.sps = &sps; sps.r = &raw; fc.frame = &frame; fc.tab.cus = &first;
    fc.tab.sz.ibc_buffer_width = 64;
    fc.vvcdsp.intra.intra_pred = plane;
    fc.vvcdsp.intra.intra_cclm_pred = cclm;
    raw.sps_chroma_format_idc = format;
    raw.sps_ibc_enabled_flag = !!(sample & 8);
    sps.ctb_log2_size_y = 5; sps.ctb_size_y = 32;
    sps.pixel_shift = !!(sample & 4);
    sps.bit_depth = 8 + 2 * sps.pixel_shift; sps.log2_transform_range = 15;
    for (int c = 0; c < 3; c++) {
        sps.hshift[c] = c && (format == 1 || format == 2);
        sps.vshift[c] = c && format == 1;
        memcpy(out->pixels[c], picture, SIZE);
        memcpy(out->ring[c], reference, SIZE);
        frame.data[c] = out->pixels[c] + (negative ? (ROWS - 1) * PITCH : 0);
        frame.linesize[c] = negative ? -PITCH : PITCH;
        fc.tab.ibc_vir_buf[c] = out->ring[c];
    }
}

static void blocks(int sample)
{
    memset(cu, 0, sizeof(cu));
    memset(tus, 0, sizeof(tus));
    const int format = raw.sps_chroma_format_idc;
    for (int i = 0; i < 3; i++) {
        CodingUnit *b = &cu[i];
        const int mode = (sample / 32 + i) % 5, split = (sample / 3 + i) % 3;
        const int count = mode == MODE_INTRA && split ? 4 : 1;
        b->pred_mode = mode; b->coded_flag = !!((sample + i) & 2);
        b->ciip_flag = mode == MODE_INTER && (sample & 32);
        b->tree_type = format ? (sample / 7 + i) % 3 : SINGLE_TREE;
        b->isp_split_type = split; b->num_intra_subpartitions = count;
        b->intra_pred_mode_c = ((sample + i) & 1) ? INTRA_DC : INTRA_LT_CCLM + sample % 3;
        b->x0 = i * 16; b->y0 = (sample % 3) * 32;
        b->cb_width = b->cb_height = 8;
        /* Both signs of a vector whose reference wraps at the right edge. */
        b->pu.mi.mv[L0][0].x = (63 - b->x0) * 16 - ((sample & 1) ? 1024 : 0);
        b->pu.mi.mv[L0][0].y = (12 - (b->y0 & 31)) * 16;
        for (int j = 0; j < count; j++) {
            TransformUnit *t = &tus[i][j];
            t->next = j + 1 < count ? t + 1 : NULL;
            t->width = split == ISP_VER_SPLIT ? 8 / count : 8;
            t->height = split == ISP_HOR_SPLIT ? 8 / count : 8;
            t->x0 = b->x0 + (split == ISP_VER_SPLIT ? j * t->width : 0);
            t->y0 = b->y0 + (split == ISP_HOR_SPLIT ? j * t->height : 0);
            if (mode == MODE_PLT) {
                const int end = format && b->tree_type != DUAL_TREE_LUMA ? 3 : 1;
                for (int c = b->tree_type == DUAL_TREE_CHROMA; c < end; c++) {
                    TransformBlock *tb = &t->tbs[t->nb_tbs++];
                    tb->c_idx = c; tb->coeffs = palette[c];
                    tb->tb_width = 8 >> sps.hshift[c]; tb->tb_height = 8 >> sps.vshift[c];
                }
            }
        }
        b->tus.head = tus[i]; b->next = i < 2 ? b + 1 : NULL;
    }
    first = cu;
}

static void run(Output *result, int sample, int checked)
{
    frame_context(result, sample);
    blocks(sample);
    if (sample >= 960) {
        /* A coded CU can exhaust the areas and still release the list. An
         * uncoded CU on the same list returns before releasing it. */
        cu[0].pred_mode = cu[1].pred_mode = MODE_INTER;
        cu[0].tree_type = cu[1].tree_type = DUAL_TREE_LUMA;
        cu[0].coded_flag = 1; cu[1].coded_flag = 0;
        cu[0].tus.head = excess;
        cu[0].next = sample == 961 ? &cu[1] : NULL;
        cu[1].next = NULL;
    }
    result->status = (checked ? ff_vvc_reconstruct : stock_reconstruct)(&lc, 0, sample & 1, (sample >> 1) & 1);
    memcpy(out->counts, lc.num_ras, sizeof(out->counts));
    memcpy(out->areas, lc.ras, sizeof(out->areas));
    out->vpdu[0] = lc.lmcs.x_vpdu; out->vpdu[1] = lc.lmcs.y_vpdu;
}

int main(void)
{
    static Output stock, vive;
    for (int i = 0; i < SIZE; i++) {
        picture[i] = i * 37 + (i >> 7);
        reference[i] = i * 13 + (i >> 5);
    }
    for (int c = 0; c < 3; c++) for (int i = 0; i < 256; i++)
        palette[c][i] = 0x13572468U * (unsigned)(1 + c + i);
    excess = av_calloc(MAX_PARTS_IN_CTU + 1, sizeof(*excess));
    av_assert0(excess);
    for (int i = 0; i < MAX_PARTS_IN_CTU + 1; i++) {
        excess[i].width = excess[i].height = 4;
        excess[i].next = i == MAX_PARTS_IN_CTU ? NULL : &excess[i + 1];
    }
    for (int i = 0; i < 962; i++) {
        run(&stock, i, 0); run(&vive, i, 1);
        if (memcmp(&stock, &vive, sizeof(stock))) {
            fprintf(stderr, "CTU %d: status %d/%d events %u/%u areas %d,%d/%d,%d\n", i, stock.status, vive.status,
                    stock.num_events, vive.num_events, stock.counts[0], stock.counts[1], vive.counts[0], vive.counts[1]);
            return 1;
        }
    }
    av_free(excess);
    int scales = 0;
    lc.cu = cu;
    for (int depth = 8; depth <= 16; depth += 2) for (int qp = -48; qp <= 112; qp++)
        for (int c = 0; c < 3; c++) for (int ts = 0; ts < 2; ts++) for (int minimum = 0; minimum < 8; minimum++) {
            sps.bit_depth = depth; sps.qp_bd_offset = 6 * (depth - 8);
            raw.sps_min_qp_prime_ts = minimum;
            cu[0].qp[c] = qp; cu[0].act_enabled_flag = !!(qp & 1);
            TransformUnit t = { 0 };
            TransformBlock a = { .c_idx=c, .ts=ts, .log2_tb_width=3, .log2_tb_height=3 }, b = a;
            int r = stock_palette_scale(&lc, &t, &a), v = ff_vvc_palette_derive_scale(&lc, &t, &b);
            if (r != v || a.qp != b.qp) {
                fprintf(stderr, "palette scale %d/%d at depth %d qp %d c %d ts %d min %d\n", r, v, depth, qp, c, ts, minimum);
                return 1;
            }
            scales++;
        }
    printf("962 CTU traces, picture and IBC plane pairs; %d palette scales matched\n", scales);
    return 0;
}
