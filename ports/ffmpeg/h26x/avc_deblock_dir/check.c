/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "config.h"
#define ff_h264_filter_mb      stock_avc_filter_mb
#define ff_h264_filter_mb_fast stock_avc_filter_mb_fast
#include "libavcodec/h264_loopfilter.c"
#undef ff_h264_filter_mb
#undef ff_h264_filter_mb_fast
#include "avc_deblock_dir_adapter.h"
#include <stdio.h>
#include <string.h>

/* Compare what FFmpeg actually sends to its DSP: the operation, plane
 * address, byte stride, thresholds and signed per-segment clipping limits. */
enum { PITCH = 96, ROWS = 40, PLANE = PITCH * ROWS };
static uint8_t image[3 * PLANE];
typedef struct Edge {
    int op, pos, stride, alpha, beta, tc[4];
} Edge;
typedef struct Trace {
    Edge edges[16];
    int size;
} Trace;
static Trace current;

static void capture(int op, uint8_t *p, ptrdiff_t stride, int alpha, int beta, const int8_t *tc)
{
    Edge *edge = &current.edges[current.size++];
    *edge = (Edge){ .op=op, .pos=p - image, .stride=stride, .alpha=alpha, .beta=beta };
    if (tc)
        for (int i = 0; i < 4; i++) edge->tc[i] = tc[i];
}
#define CAPTURE(name, number) \
static void trace_##name(uint8_t *p, ptrdiff_t s, int a, int b, int8_t *tc) \
{ capture(number,p,s,a,b,tc); } \
static void trace_##name##_intra(uint8_t *p, ptrdiff_t s, int a, int b) \
{ capture(number + 4,p,s,a,b,NULL); }
CAPTURE(h_luma, 0)
CAPTURE(h_chroma, 1)
CAPTURE(v_luma, 2)
CAPTURE(v_chroma, 3)
#undef CAPTURE

static uint32_t rng = 0x1395dff0;
static uint32_t next(void)
{
    rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5;
    return rng;
}

static int kind(void)
{
    static const int partitions[] = { MB_TYPE_INTRA4x4, MB_TYPE_INTRA16x16, MB_TYPE_INTRA_PCM,
                                      MB_TYPE_16x16, MB_TYPE_16x8, MB_TYPE_8x16, MB_TYPE_8x8 };
    return partitions[next() % FF_ARRAY_ELEMS(partitions)] |
           ((next() & 1) ? MB_TYPE_8x8DCT : 0) | ((next() & 1) ? MB_TYPE_INTERLACED : 0);
}

int main(void)
{
    static H264Context h;
    static H264SliceContext sl;
    static SPS sps;
    static PPS pps;
    uint32_t types[32];
    int8_t qp[32];
    uint16_t cbp[32];
    uint8_t coded[32][48];
    const int mb = 20;
    unsigned calls = 0;
    h.mb_stride = 6;
    h.ps.sps = &sps;
    h.ps.pps = &pps;
    h.cur_pic.qscale_table = qp;
    h.cur_pic.mb_type = types;
    h.cbp_table = cbp;
    h.non_zero_count = coded;
#define BIND(field, name) h.h264dsp.field = trace_##name; h.h264dsp.field##_intra = trace_##name##_intra
    BIND(h_loop_filter_luma, h_luma);
    BIND(h_loop_filter_chroma, h_chroma);
    BIND(v_loop_filter_luma, v_luma);
    BIND(v_loop_filter_chroma, v_chroma);
#undef BIND
    for (int q = 0; q <= QP_MAX_NUM; q++) {
        pps.chroma_qp_table[0][q] = FFMAX(0, q - 3);
        pps.chroma_qp_table[1][q] = FFMIN(QP_MAX_NUM, q + 2);
    }

    for (int trial = 0; trial < 30000; trial++) {
        int y = 2 + (trial & 1), type = kind(), dir = next() & 1, first = next() % 4 == 0;
        int limit = next() & 1 ? 4 : 2, enable = next() % 5 != 0;
        int chroma = sps.chroma_format_idc = next() & 3;
        unsigned pitch = PITCH, uvpitch = 40;
        h.pixel_shift = next() & 1;
        h.mb_aff_frame = next() & 1;
        h.picture_structure = 1 + next() % 3;
        pps.cabac = next() & 1;
        sl.cbp = next() & (next() & 1 ? 15 : 0);
        sl.list_count = 1 + (next() & 1);
        sl.top_mb_xy = mb - h.mb_stride;
        for (int i = 0; i < 32; i++) {
            types[i] = kind();
            cbp[i] = next();
            qp[i] = 28 + next() % 22;
            for (int j = 12; j < 16; j++) coded[i][j] = next() % 4 == 0;
        }
        sl.left_type[LTOP] = next() % 8 == 0 ? 0 : types[mb-1];
        sl.top_type = next() % 8 == 0 ? 0 : types[sl.top_mb_xy];
        sl.chroma_qp[0] = 26 + next() % 19;
        sl.chroma_qp[1] = 26 + next() % 19;
        for (int i = 0; i < 40; i++) {
            sl.non_zero_count_cache[i] = trial % 4 && next() % 5 == 0;
            for (int list = 0; list < 2; list++) {
                /* Include swapped B lists, matching/sentinel references,
                 * opposite int16 extremes and exact integer-pel thresholds. */
                int which = trial % 3 == 0 ? list ^ (i & 1) : list;
                sl.ref_cache[list][i] = trial % 5 < 3 ? which : (int)(next() % 4) - 1;
                for (int axis = 0; axis < 2; axis++) {
                    int mv = (int)(next() % 9) - 4;
                    if (trial % 4 == 0) mv = which * 4;
                    if (trial % 17 == 0) mv = next() & 1 ? INT16_MIN : INT16_MAX;
                    sl.mv_cache[list][i][axis] = mv;
                }
            }
        }

        int a = 47 + next() % 8, b = 47 + next() % 8;
        uint8_t *luma=image+3*PITCH+8, *u=image+PLANE+3*PITCH+8, *v=u+PLANE;
        current = (Trace){0};
        filter_mb_dir(&h,&sl,2,y,luma,u,v,pitch,uvpitch,mb,type,limit,first,a,b,enable,dir);
        Trace reference = current;
        current = (Trace){0};
        avc_filter_direction(&h,&sl,2,y,luma,u,v,pitch,uvpitch,mb,type,limit,first,a,b,enable,dir);
        if (current.size != reference.size || memcmp(current.edges, reference.edges, current.size*sizeof(Edge))) {
            fprintf(stderr, "trial=%d mode=%x l=%x t=%x dir=%d first=%d y=%d format=%d chroma=%d "
                            "mbaff=%d list_count=%d expected=%d actual=%d\n",
                    trial,type,sl.left_type[LTOP],sl.top_type,dir,first,y,chroma,enable,
                    h.mb_aff_frame,sl.list_count,reference.size,current.size);
            for (int j = 0; j < FFMAX(reference.size, current.size); j++) {
                Edge x = reference.edges[j], z = current.edges[j];
                fprintf(stderr, "%d: op=%d/%d plane-offset=%d/%d stride=%d/%d alpha=%d/%d "
                        "tc=(%d,%d,%d,%d)/(%d,%d,%d,%d)\n", j,x.op,z.op,x.pos,z.pos,
                        x.stride,z.stride,x.alpha,z.alpha,x.tc[0],x.tc[1],x.tc[2],x.tc[3],
                        z.tc[0],z.tc[1],z.tc[2],z.tc[3]);
            }
            return 1;
        }
        calls += current.size;
    }
    printf("30000 directional macroblocks, %u identical ordered DSP calls\n",calls);
    return 0;
}
