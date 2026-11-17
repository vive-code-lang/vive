/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/vvc/data.h"
#include "libavcodec/vvc/dsp.h"
#include "libavcodec/vvc/intra.h"
#include "libavutil/cpu.h"

enum { PLANAR, DC, HORIZONTAL, VERTICAL, ANGLE_H, ANGLE_V, MIP };
enum { EDGE = 2048, SIDE = 64, GAP = 9, PAD = 5 };
static uint16_t edges[4][2][2 * EDGE + 1], block[(SIDE + GAP) * (SIDE + 2)];
static uint8_t reference[sizeof(block)];
static int reading;
static unsigned calls[7];
static size_t total;

static void prepare_edges(int depth)
{
    unsigned state = 0xb19c2f45, mask = (1u << depth) - 1;
    for (int p = 0; p < 4; p++)
        for (int e = 0; e < 2; e++)
            for (int i = 0; i < 2 * EDGE + 1; i++) {
                unsigned sample;
                state ^= state << 13; state ^= state >> 17; state ^= state << 5;
                switch (p) {
                case 0: sample = 0; break;
                case 1: sample = (i + e) & 1 ? mask : 0; break;
                case 2: sample = ((i * (e + 3)) ^ (i >> (e + 1))) & mask; break;
                default: sample = state & mask; break;
                }
                if (depth == 8) ((uint8_t *)edges[p][e])[i] = sample;
                else edges[p][e][i] = sample;
            }
}

static void trial(const VVCIntraDSPContext *dsp, int depth, int kind, int w, int h,
                  int mode, int ref, int filter, int cf, int pdpc, int transposed, int reverse, int pattern)
{
    int unit = depth == 8 ? 1 : 2, pitch = w + GAP, stride = reverse ? -pitch : pitch;
    size_t bytes = ((h - 1) * pitch + w + 2 * PAD) * unit;
    const uint8_t *top = (uint8_t *)edges[pattern][0] + EDGE * unit;
    const uint8_t *left = (uint8_t *)edges[pattern][1] + EDGE * unit;
    uint8_t *dst = (uint8_t *)block + (PAD + (reverse ? (h - 1) * pitch : 0)) * unit;
    memset(block, 0xa7, bytes);
    switch (kind) {
    case PLANAR: dsp->pred_planar(dst, top, left, w, h, stride); break;
    case DC: dsp->pred_dc(dst, top, left, w, h, stride); break;
    case HORIZONTAL: dsp->pred_h(dst, left, w, h, stride); break;
    case VERTICAL: dsp->pred_v(dst, top, w, h, stride); break;
    case ANGLE_H: dsp->pred_angular_h(dst, top, left, w, h, stride, cf, mode, ref, filter, pdpc); break;
    case ANGLE_V: dsp->pred_angular_v(dst, top, left, w, h, stride, cf, mode, ref, filter, pdpc); break;
    case MIP: dsp->pred_mip(dst, top, left, w, h, stride, mode, transposed); break;
    }
    if (reading) {
        if (fread(reference, 1, bytes, stdin) != bytes) { fprintf(stderr,"short reference\n"); exit(1); }
        if (memcmp(block, reference, bytes)) {
            size_t i = 0;
            while (((uint8_t *)block)[i] == reference[i]) i++;
            fprintf(stderr, "kind=%d depth=%d %dx%d mode=%d ref=%d filter=%d c=%d pdpc=%d transpose=%d stride=%d pattern=%d byte=%zu got=%u expected=%u\n",
                    kind,depth,w,h,mode,ref,filter,cf,pdpc,transposed,stride,pattern,i,((uint8_t *)block)[i],reference[i]);
            exit(1);
        }
    } else if (fwrite(block, 1, bytes, stdout) != bytes) { perror("write reference"); exit(1); }
    calls[kind]++;
    total += bytes;
}

static int matrix_bytes(void)
{
    const int count[] = {16, 8, 6};
    const size_t stride[] = {64, 128, 448};
    for (int id = 0; id < 3; id++) {
        const uint8_t *base = ff_vvc_get_mip_matrix(id, 0);
        for (int mode = 0; mode < count[id]; mode++) {
            const uint8_t *matrix = ff_vvc_get_mip_matrix(id, mode);
            if ((uintptr_t)matrix - (uintptr_t)base != mode * stride[id] ||
                fwrite(matrix, stride[id], 1, stdout) != 1)
                return 1;
        }
    }
    return ff_vvc_get_mip_matrix(-1, 0) != ff_vvc_get_mip_matrix(2, 0);
}

int main(int argc, char **argv)
{
    static const int refs[] = { 0, 1, 3 };
    if (argc == 2 && !strcmp(argv[1], "matrices")) return matrix_bytes();
    if (argc != 2 || (strcmp(argv[1], "write") && strcmp(argv[1], "compare"))) return 2;
    reading = !strcmp(argv[1], "compare");
    av_force_cpu_flags(0);
    for (int depth = 8; depth <= 12; depth += 2) {
        VVCDSPContext dsp;
        ff_vvc_dsp_init(&dsp, depth);
        prepare_edges(depth);
        for (int w = 2; w <= SIDE; w *= 2)
            for (int h = 2; h <= SIDE; h *= 2) {
                for (int kind = PLANAR; kind <= VERTICAL; kind++)
                    for (int p = 0; p < 4; p++)
                        trial(&dsp.intra, depth, kind, w, h, 0, 0, 0, 0, 0, 0, p & 1, p);
                if (w < 4 || h < 4) continue;
                int id = ff_vvc_get_mip_size_id(w, h);
                int modes = id == 0 ? 16 : id == 1 ? 8 : 6;
                for (int m = 0; m < modes; m++)
                    for (int t = 0; t <= 1; t++)
                        for (int p = 0; p < 4; p++)
                            trial(&dsp.intra, depth, MIP, w, h, m, 0, 0, 0, 0, t, (m + t + p) & 1, p);
                for (int m = -14; m <= 80; m++) {
                    int kind = m >= 34 ? ANGLE_V : ANGLE_H;
                    if (m == 0 || m == 1 || m == 18 || m == 50) continue;
                    for (int i = 0; i < 3; i++) {
                        int c = i && ((m + 15 + i) & 1) ? i : 0;
                        int ref = c ? 0 : refs[i];
                        int pdpc = ff_vvc_need_pdpc(w, h, 0, m, ref);
                        for (int f = 0; f < 2; f++)
                            trial(&dsp.intra, depth, kind, w, h, m, ref, f, c, pdpc, 0,
                                  (m + 15 + i + f) & 1, 1 + (m + 15 + i + f) % 3);
                    }
                }
            }
    }
    if (reading && getchar() != EOF) return 1;
    fprintf(stderr, "planar=%u dc=%u h=%u v=%u angular-h=%u angular-v=%u mip=%u bytes=%zu\n",
            calls[0],calls[1],calls[2],calls[3],calls[4],calls[5],calls[6],total);
    return 0;
}
