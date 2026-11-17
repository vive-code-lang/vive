/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include "libavutil/cpu.h"
#ifdef MOTION_STOCK_SOURCE
#include MOTION_STOCK_SOURCE
#else
#include "libavcodec/vvc/inter.c"
#endif

typedef __typeof__(emulated_edge) MotionEdge;
extern MotionEdge *const stock_motion_edge;
#ifdef MOTION_STOCK_SOURCE
MotionEdge *const stock_motion_edge = emulated_edge;
#else

enum { PITCH = 384, ROWS = 480, OUT_BYTES = EDGE_EMU_BUFFER_STRIDE * 2 * 40 };
static uint8_t input[PITCH * ROWS], output[OUT_BYTES], expected[OUT_BYTES];
static const uint8_t *origin = input + PITCH * (ROWS / 2) + 32;
static VVCLocalContext lc;
static VVCFrameContext fc;
static SliceContext sc;
static H266RawSliceHeader sh;
static VVCSPS reference_sps, current_sps;
static VVCPPS pps;
static VVCFrame ref;
static VideoDSPContext native;
static int trace_only;

typedef struct Observation {
    int64_t calls[2][10];
    int64_t count, temporary, offset, stride;
} Observation;
static Observation *current;

static void copy(uint8_t *dst, const uint8_t *src, ptrdiff_t ds, ptrdiff_t ss,
                 int bw, int bh, int x, int y, int pw, int ph)
{
    int64_t args[] = { dst - output, src - origin, ds, ss, bw, bh, x, y, pw, ph };
    memcpy(current->calls[current->count++], args, sizeof(args));
    if (!trace_only)
        native.emulated_edge_mc(dst, src, ds, ss, bw, bh, x, y, pw, ph);
}

static void observe(MotionEdge *worker, Observation *record, ptrdiff_t stride,
                    int sx, int sy, int x, int y, int w, int h, int wrap, int ch, int before, int after)
{
    const uint8_t *p = origin;
    memset(record, 0, sizeof(*record));
    memset(output, 0xa7, sizeof(output));
    current = record;
    worker(&lc, output, &p, &stride, &ref, sx, sy, x, y, w, h, wrap, ch, before, after);
    record->temporary = (uintptr_t)p >= (uintptr_t)output && (uintptr_t)p < (uintptr_t)(output + sizeof(output));
    record->offset = p - (record->temporary ? output : origin);
    record->stride = stride;
}

int main(void)
{
    static const int rects[][4] = {{0, 0, 96, 80}, {12, 16, 64, 48}, {64, 48, 32, 32}, {40, 32, 0, 0}};
    unsigned native_calls[3] = {0}, malformed = 0;
    av_force_cpu_flags(0);
    lc.fc = &fc; lc.sc = &sc; sc.sh.r = &sh;
    fc.ps.sps = &current_sps; fc.vdsp.emulated_edge_mc = copy;
    ref.sps = &reference_sps; ref.pps = &pps;
    reference_sps.min_cb_log2_size_y = 2;
    pps.width = 96; pps.height = 80;
    for (int j = 0; j < 4; j++) {
        pps.subpic_x[j] = rects[j][0]; pps.subpic_y[j] = rects[j][1];
        pps.subpic_width[j] = rects[j][2]; pps.subpic_height[j] = rects[j][3];
    }
    for (int i = 0; i < sizeof(input); i++)
        input[i] = (i * 73u + (i >> 4) * 29u) >> 3;
    for (int depth = 8; depth <= 12; depth += 2) {
        ff_videodsp_init(&native, depth);
        reference_sps.pixel_shift = depth != 8;
        for (int fmt = 0; fmt < 4; fmt++) for (int rect = 0; rect < 4; rect++) {
            int ch = fmt != 0, hs = fmt >= 2, vs = fmt == 3;
            reference_sps.hshift[ch] = hs; reference_sps.vshift[ch] = vs;
            sh.curr_subpic_idx = rect;
            trace_only = rect == 3;
            current_sps.pixel_shift = trace_only ? !reference_sps.pixel_shift : reference_sps.pixel_shift;
            int pw = pps.width >> hs, ph = pps.height >> vs;
            for (int variant = 0; variant < 8; variant++) {
                int w = 4 << (variant % 3), h = 4 << ((variant + 1) % 3);
                int before = variant == 0 ? 0 : ch ? 1 : 3, after = before + 1;
                pps.ref_wraparound_offset = (variant & 2) ? 12 : 20;
                int xx[] = {-pw - w, -w - after, -1, 0, before, 12, pw / 2,
                            pw - w - after, pw - before, pw - 1, pw, pw + w};
                int yy[] = {-h, -1, before, ph / 2, ph - h, ph + h};
                for (int ix = 0; ix < FF_ARRAY_ELEMS(xx); ix++)
                    for (int iy = 0; iy < FF_ARRAY_ELEMS(yy); iy++)
                        for (int wrap = 0; wrap <= 1; wrap++) {
                            Observation a, b;
                            int x = xx[ix], y = yy[iy], sx = x, sy = y;
                            if (variant & 1) sx += (ix & 1) ? 3 : -3;
                            if (variant & 2) sy += (iy & 1) ? -2 : 2;
                            ptrdiff_t stride = (variant & 4) ? -PITCH : PITCH;
                            observe(stock_motion_edge, &a, stride, sx, sy, x, y, w, h, wrap, ch, before, after);
                            memcpy(expected, output, sizeof(output));
                            observe(emulated_edge, &b, stride, sx, sy, x, y, w, h, wrap, ch, before, after);
                            if (memcmp(&a, &b, sizeof(a)) || memcmp(output, expected, sizeof(output))) {
                                fprintf(stderr, "depth=%d fmt=%d rect=%d variant=%d x=%d y=%d wrap=%d\n",
                                        depth, fmt, rect, variant, x, y, wrap);
                                return 1;
                            }
                            if (trace_only) malformed++;
                            else native_calls[a.count]++;
                        }
            }
        }
    }
    printf("direct=%u single-copy=%u two-copy=%u malformed call traces=%u\n",
           native_calls[0], native_calls[1], native_calls[2], malformed);
    return 0;
}
#endif
