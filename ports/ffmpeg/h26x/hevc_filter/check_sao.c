/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "config.h"
#include "libavutil/cpu.h"
#ifdef VIVE_CHECK_VVC_SAO
#include "libavcodec/vvc/dsp.h"
#include "libavcodec/vvc/ctu.h"
#include "vvc_sao_adapter.h"
typedef VVCDSPContext CodecDSP;
#define FF_SAO_INIT(context, depth) ff_vvc_dsp_init(context, depth)
#define SURFACE_SAO_INIT(context, depth) ff_vive_vvc_sao_init(&(context)->sao, depth)
#define BAND(context) (context).sao.band_filter
#define EDGE(context) (context).sao.edge_filter
#define RESTORE(context) (context).sao.edge_restore
#else
#include "libavcodec/hevc/dsp.h"
#include "sao_adapter.h"
typedef HEVCDSPContext CodecDSP;
#define FF_SAO_INIT(context, depth) ff_hevc_dsp_init(context, depth)
#define SURFACE_SAO_INIT(context, depth) ff_vive_hevc_filter_init(context, depth)
#define BAND(context) (context).sao_band_filter
#define EDGE(context) (context).sao_edge_filter
#define RESTORE(context) (context).sao_edge_restore
#endif

enum { PITCH = 2 * MAX_PB_SIZE + AV_INPUT_BUFFER_PADDING_SIZE, ROWS = MAX_PB_SIZE + 2 };
typedef struct { _Alignas(32) uint8_t bytes[ROWS * PITCH]; } Plane;

static void sample_pattern(Plane *p, int depth)
{
    unsigned seed = 107;
    const int unit = 1 + (depth > 8), limit = (1 << depth) - 1;
    for (size_t i = 0; i < sizeof(p->bytes); i += unit) {
        seed = 1664525u * seed + 1013904223u;
        unsigned value = (seed >> 11) & limit;
        if (seed & 1) value = (seed & 4) ? limit : 0;
        if (unit == 1) p->bytes[i] = value;
        else {
            uint16_t native = value;
            memcpy(p->bytes + i, &native, sizeof(native));
        }
    }
}

static int different(const Plane *a, const Plane *b, const char *which,
                     int depth, int w, int h, int mode, int mask, int flags)
{
    if (!memcmp(a, b, sizeof(*a))) return 0;
    size_t i = 0;
    while (a->bytes[i] == b->bytes[i]) i++;
    fprintf(stderr, "%s d=%d w=%d h=%d mode=%d borders=%d flags=%d byte[%zu]=%u/%u\n",
            which, depth, w, h, mode, mask, flags, i, a->bytes[i], b->bytes[i]);
    return 1;
}

int main(void)
{
    const int depths[] = {
        8, 10, 12,
#ifndef VIVE_CHECK_VVC_SAO
        9,
#endif
    };
    const int rectangles[][2] = {{1, 1}, {2, 5}, {7, 1}, {8, 8}, {16, 7}, {31, 9}, {32, 16}, {63, 4}, {64, 64},
#ifdef VIVE_CHECK_VVC_SAO
                                 {96, 17}, {127, 8}, {128, 128},
#endif
    };
    unsigned bands = 0, edges = 0, restores = 0;
    av_force_cpu_flags(0);
    for (unsigned depth_i = 0; depth_i < sizeof(depths) / sizeof(*depths); depth_i++) {
        CodecDSP stock = {0}, checked = {0};
        const int depth = depths[depth_i], unit = 1 + (depth > 8);
        FF_SAO_INIT(&stock, depth);
        SURFACE_SAO_INIT(&checked, depth);
        Plane source, a, b;
        sample_pattern(&source, depth);
        for (unsigned r = 0; r < sizeof(rectangles) / sizeof(*rectangles); r++) {
            const int w = rectangles[r][0], h = rectangles[r][1], slot = r % FF_ARRAY_ELEMS(BAND(stock));
            for (int flags = 0; flags < 4; flags++) {
                const int ds = flags & 1 ? -PITCH : PITCH, ss = flags & 2 ? -PITCH : PITCH;
                const int d0 = (ds < 0 ? h : 1) * PITCH + unit;
                const int s0 = (ss < 0 ? h : 1) * PITCH + unit, halo = PITCH + unit;
                const int16_t offsets[] = {-9, 31, -28, 7, 63};
                for (int first = 0; first < 32; first++)
                for (int inplace = 0; inplace < 2; inplace++) {
                    a = b = source;
                    BAND(stock)[slot](a.bytes + d0, inplace ? a.bytes + d0 : source.bytes + s0,
                        ds, inplace ? ds : ss, offsets, first, w, h);
                    BAND(checked)[slot](b.bytes + d0, inplace ? b.bytes + d0 : source.bytes + s0,
                        ds, inplace ? ds : ss, offsets, first, w, h);
                    if (different(&a, &b, "band", depth, w, h, first, inplace, flags)) return 1;
                    bands++;
                }
                for (int dir = 0; dir < 4; dir++) {
                    memset(&a, 0xa5, sizeof(a)); b = a;
                    EDGE(stock)[slot](a.bytes + d0, source.bytes + halo, ds, offsets, dir, w, h);
                    EDGE(checked)[slot](b.bytes + d0, source.bytes + halo, ds, offsets, dir, w, h);
                    if (different(&a, &b, "edge", depth, w, h, dir, 0, flags)) return 1;
                    edges++;
                    for (int mode = 0; mode < 2; mode++)
                    for (int mask = 0; mask < 16; mask++) {
                        SAOParams sao = {0};
                        int component = mask % 3;
                        int border[] = {mask & 1, mask & 2, mask & 4, mask & 8};
                        memcpy(sao.offset_val[component], offsets, sizeof(offsets));
                        sao.eo_class[component] = dir;
                        for (int pattern = 0; pattern < (mode ? 16 : 1); pattern++) {
                            uint8_t v[] = {!border[0] && (pattern & 1), !border[2] && (pattern & 4)};
                            uint8_t z[] = {!border[1] && (pattern & 2), !border[3] && (pattern & 8)};
                            uint8_t diag[4];
                            for (int i = 0; i < 4; i++)
                                diag[i] = !border[i] && !border[(i + 1) % 4] &&
                                          ((pattern >> ((i + 1) % 4) ^ pattern >> i) & 1);
                            memset(&a, 0xa5, sizeof(a)); b = a;
                            RESTORE(stock)[mode](a.bytes + d0, source.bytes + s0, ds, ss, &sao,
                                border, w, h, component, v, z, diag);
                            RESTORE(checked)[mode](b.bytes + d0, source.bytes + s0, ds, ss, &sao,
                                border, w, h, component, v, z, diag);
                            if (different(&a, &b, "restore", depth, w, h, dir, mask, pattern)) return 1;
                            restores++;
                        }
                    }
                }
            }
        }
    }
    printf("%u band, %u edge, %u restoration stock plane comparisons\n", bands, edges, restores);
}
