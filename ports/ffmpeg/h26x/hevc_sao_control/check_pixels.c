/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>

/* Compile the static stock callbacks from the pinned FFmpeg tree. */
#define copy_CTB stock_copy_CTB
#define copy_pixel stock_copy_pixel
#define copy_vert stock_copy_vert
#define copy_CTB_to_hv stock_save
#define restore_tqb_pixels stock_restore
#define sao_filter_CTB stock_ctb
#include "libavcodec/hevc/filter.c"
#undef copy_CTB
#undef copy_pixel
#undef copy_vert
#undef copy_CTB_to_hv
#undef restore_tqb_pixels
#undef sao_filter_CTB
#include "libavutil/cpu.h"
#include "ctb_adapter.h"

enum { PITCH = 160, ROWS = 64, CACHE = 2048 };
typedef struct { _Alignas(32) uint8_t data[ROWS * PITCH]; } Plane;
static Plane input, reference, actual;

static int copies(void)
{
    unsigned cases = 0;
    for (int width = 1; width <= 128; width++)
    for (int mode = 0; mode < 16; mode++) {
        const int height = 1 + (width + mode) % (ROWS - 1);
        const int ss = (mode & 1 ? -1 : 1) * (PITCH - !!(mode & 4));
        const int ds = (mode & 2 ? -1 : 1) * PITCH;
        const int source = (ss < 0 ? (height - 1) * -ss : 0) + !!(mode & 8);
        const int target = ds < 0 ? (height - 1) * -ds : 0;
        memset(&reference, 0x91, sizeof(reference));
        actual = reference;
        stock_copy_CTB(reference.data + target, input.data + source, width, height, ds, ss);
        copy_CTB(actual.data + target, input.data + source, width, height, ds, ss);
        if (memcmp(&actual, &reference, sizeof(actual))) {
            fprintf(stderr, "CTB copy width %d, mode %d\n", width, mode);
            return -1;
        }
        cases++;
    }
    return cases;
}

static int borders_and_bypass(void)
{
    static HEVCSPS sps = { .width = 112, .height = 80, .ctb_width = 4, .ctb_height = 3,
        .log2_min_pu_size = 2, .min_pu_width = 28, .min_pu_height = 20 };
    static HEVCPPS pps;
    static HEVCLayerContext l;
    static uint8_t pcm[29 * 21], h[2][CACHE], v[2][CACHE];
    unsigned cases = 0;
    l.is_pcm = pcm;
    for (int format = 0; format < 8; format++)
    for (int cy = 0; cy < sps.ctb_height; cy++)
    for (int cx = 0; cx < sps.ctb_width; cx++)
    for (int sign = 0; sign < 4; sign++) {
        const int c = (cx + cy) % 3, shift = format & 1, hs = (format >> 1) & 1, vs = format >> 2;
        sps.pixel_shift = shift; sps.hshift[c] = hs; sps.vshift[c] = vs;
        const int fx = cx * 32, fy = cy * 32;
        const int w = FFMIN(32, sps.width - fx) >> hs, hgt = FFMIN(32, sps.height - fy) >> vs;
        const int ds = sign & 1 ? -PITCH : PITCH, ss = sign & 2 ? -PITCH : PITCH;
        const int source = ss < 0 ? (hgt - 1) * PITCH : 0;
        const int target = ds < 0 ? (hgt - 1) * PITCH : 0;
        memset(h, 0xba, sizeof(h)); memset(v, 0xef, sizeof(v));
        for (int k = 0; k < 2; k++) {
            l.sao_pixel_buffer_h[c] = h[k]; l.sao_pixel_buffer_v[c] = v[k];
            (k ? copy_CTB_to_hv : stock_save)(&l, &sps, input.data + source, ss,
                fx >> hs, fy >> vs, w, hgt, c, cx, cy);
        }
        if (memcmp(h[0], h[1], CACHE) || memcmp(v[0], v[1], CACHE)) {
            fprintf(stderr, "SAO cache format=%d CTB=(%d,%d) signs=%d\n", format, cx, cy, sign);
            return -1;
        }
        cases++;
        for (int flags = 0; flags < 8; flags++) {
            pps.transquant_bypass_enable_flag = flags & 1;
            sps.pcm_enabled = (flags >> 1) & 1;
            sps.pcm_loop_filter_disabled = flags >> 2;
            for (unsigned i = 0; i < sizeof(pcm); i++)
                pcm[i] = (((19 * i + cx + cy) % 7) < 3);
            memset(&reference, 0xaa, sizeof(reference));
            actual = reference;
            stock_restore(&l, &pps, &sps, reference.data + target, input.data + source, ds, ss,
                          fx, fy, w, hgt, c);
            restore_tqb_pixels(&l, &pps, &sps, actual.data + target, input.data + source, ds, ss,
                               fx, fy, w, hgt, c);
            if (memcmp(&actual, &reference, sizeof(actual))) {
                fprintf(stderr, "bypass format=%d CTB=(%d,%d) signs=%d flags=%d\n",
                        format, cx, cy, sign, flags);
                return -1;
            }
            cases++;
        }
    }
    return cases;
}

enum { FRAME_W = 112, FRAME_H = 80, FRAME_PITCH = 256, CTB = 32, NX = 4, NY = 3, NB = NX * NY };

typedef struct Picture {
    HEVCContext ctx;
    HEVCLocalContext local;
    HEVCLayerContext layer;
    HEVCFrame cur;
    AVFrame frame;
    SAOParams sao[NB];
    _Alignas(32) uint8_t planes[3][FRAME_H * FRAME_PITCH];
    uint8_t h[3][CACHE], v[3][CACHE];
} Picture;

static void picture(Picture *p, const HEVCSPS *s, int depth, int variant,
                    uint8_t *pcm, int32_t *slice, uint8_t *cross)
{
    p->ctx.cur_frame = &p->cur; p->cur.f = &p->frame;
    p->local.parent = &p->ctx;
    p->layer.is_pcm = pcm; p->layer.tab_slice_address = slice;
    p->layer.filter_slice_edges = cross; p->layer.sao = p->sao;
    ff_hevc_dsp_init(&p->ctx.hevcdsp, depth);
    memset(p->local.edge_emu_buffer, 0xad, sizeof(p->local.edge_emu_buffer));
    memset(p->h, 0xa4, sizeof(p->h)); memset(p->v, 0xbe, sizeof(p->v));
    for (int c = 0; c < 3; c++) {
        const int height = s->height >> s->vshift[c];
        int reverse = (variant >> (c % 2)) & 1;
        p->frame.linesize[c] = reverse ? -FRAME_PITCH : FRAME_PITCH;
        p->frame.data[c] = p->planes[c] + (reverse ? (height - 1) * FRAME_PITCH : 0);
        p->layer.sao_pixel_buffer_h[c] = p->h[c]; p->layer.sao_pixel_buffer_v[c] = p->v[c];
        uint32_t rand = 71297u * c + variant + 1;
        for (size_t pos = 0; pos < sizeof(p->planes[c]); pos += 1u << s->pixel_shift) {
            rand = 1664525u * rand + 1013904223u;
            uint16_t v = (rand >> 13) & ((1u << depth) - 1);
            if (s->pixel_shift) memcpy(p->planes[c] + pos, &v, 2);
            else p->planes[c][pos] = v;
        }
        for (int i = 0; i < NB; i++) {
            p->sao[i].type_idx[c] = (c + i + variant) % 4 == 0 ? 0 :
                ((i + variant) % 3 == 1 ? SAO_BAND : SAO_EDGE);
            p->sao[i].eo_class[c] = (c + i + variant) % 4;
            p->sao[i].band_position[c] = (7 * i + c + variant) % 32;
            const int16_t offsets[5] = {0, 2, 5, -3, -1};
            memcpy(p->sao[i].offset_val[c], offsets, sizeof(offsets));
        }
    }
}

static int whole_ctbs(void)
{
    static Picture a, b;
    static HEVCSPS s = {.width = FRAME_W, .height = FRAME_H, .ctb_width = NX, .ctb_height = NY,
        .log2_ctb_size = 5, .log2_min_pu_size = 2, .min_pu_width = FRAME_W/4, .min_pu_height = FRAME_H/4};
    static HEVCPPS p;
    int rs_to_ts[NB], tile[NB];
    int32_t slice[NB];
    uint8_t cross[NB], pcm[(FRAME_W/4 + 1) * (FRAME_H/4 + 1)];
    p.ctb_addr_rs_to_ts = rs_to_ts; p.tile_id = tile;
    for (int i = 0; i < NB; i++) {
        int x = i % NX, y = i / NX;
        rs_to_ts[i] = (x / 2) * (2 * NY) + y * 2 + x % 2;
        tile[rs_to_ts[i]] = x / 2;
        slice[i] = rs_to_ts[i] / 4;
    }
    for (unsigned i = 0; i < sizeof(pcm); i++) pcm[i] = (i * 17 % 9) < 4;
    int cases = 0;
    const int depths[] = {8, 9, 10, 12};
    av_force_cpu_flags(0);
    for (int d = 0; d < 4; d++)
    for (int color = 0; color < 4; color++)
    for (int mode = 0; mode < 8; mode++)
    for (int order = 0; order < 4; order++) {
        int depth = depths[d];
        s.pixel_shift = depth > 8; s.chroma_format_idc = color;
        s.hshift[1] = s.hshift[2] = color == 1 || color == 2;
        s.vshift[1] = s.vshift[2] = color == 1;
        p.tiles_enabled_flag = mode & 1;
        p.loop_filter_across_tiles_enabled_flag = (mode >> 1) & 1;
        p.transquant_bypass_enable_flag = (mode >> 2) & 1;
        s.pcm_enabled = order & 1; s.pcm_loop_filter_disabled = !!(order & 2);
        for (int i = 0; i < NB; i++) cross[i] = (mode >> 1) & 1 ? 1 : (i % 4 == 1);
        picture(&a, &s, depth, mode, pcm, slice, cross);
        picture(&b, &s, depth, mode, pcm, slice, cross);
        for (int k = 0; k < NB; k++) {
            int x = k % NX, y = k / NX;
            if (order == 1) { x = NX - x - 1; y = NY - y - 1; }
            if (order == 2) { x = k / NY; y = k % NY; }
            if (order == 3 && (y & 1)) x = NX - x - 1;
            stock_ctb(&a.local, &a.layer, &a.ctx, &p, &s, x * CTB, y * CTB);
            sao_filter_CTB(&b.local, &b.layer, &b.ctx, &p, &s, x * CTB, y * CTB);
            const char *diff = memcmp(a.planes, b.planes, sizeof(a.planes)) ? "frame" :
                memcmp(a.h, b.h, sizeof(a.h)) ? "horizontal cache" :
                memcmp(a.v, b.v, sizeof(a.v)) ? "vertical cache" :
                memcmp(a.sao, b.sao, sizeof(a.sao)) ? "SAO state" : NULL;
            if (diff) {
                fprintf(stderr, "%s after CTB (%d,%d), depth=%d chroma=%d mode=%d order=%d\n",
                        diff, x, y, depth, color, mode, order);
                return -1;
            }
            cases++;
        }
    }
    return cases;
}

int main(void)
{
    for (unsigned i = 0; i < sizeof(input.data); i++)
        input.data[i] = ((i * 71) ^ (i / 91)) & 255;
    int c = copies(), b = borders_and_bypass(), ctbs = whole_ctbs();
    if (c < 0 || b < 0 || ctbs < 0) return 1;
    printf("%d scratch-plane copies, %d cache and protected-plane comparisons, %d CTB visits\n", c, b, ctbs);
    return 0;
}
