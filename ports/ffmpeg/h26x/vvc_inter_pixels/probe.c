/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "probe.h"
#include "libavutil/cpu.h"

enum { W = 128, H = 32, PITCH = W + 9, MPITCH = W * 2 + 5 };
static int16_t refs[2][W * H];
static uint16_t source[PITCH * (H + 2)], destination[PITCH * (H + 2)];
static uint8_t mask[MPITCH * H], *expected;
static size_t allocated, total, trials;
static int compare;

void vvci_observe(const char *name, const void *buffer, size_t n)
{
    if (compare) {
        if (allocated < n) {
            expected = realloc(expected, n);
            if (!expected) exit(1);
            allocated = n;
        }
        if (fread(expected, 1, n, stdin) != n) { fprintf(stderr, "short reference at %s\n", name); exit(1); }
        if (memcmp(expected, buffer, n)) {
            const uint8_t *p = buffer;
            size_t i = 0;
            while (p[i] == expected[i]) i++;
            fprintf(stderr, "%s, trial %zu byte %zu: got %u expected %u\n", name,trials,i,p[i],expected[i]);
            exit(1);
        }
    } else if (fwrite(buffer, 1, n, stdout) != n) { perror(name); exit(1); }
    total += n;
    trials++;
}

static void blend(const VVCInterDSPContext *dsp, int depth)
{
    const int unit = depth == 8 ? 1 : 2;
    for (int i = 0; i < W * H; i++) {
        refs[0][i] = (i * 103) % 24576 - 4096;
        refs[1][i] = (i * 207 + 1001) % 24576 - 4096;
    }
    for (int i = 0; i < MPITCH * H; i++) mask[i] = (i * 5 + i / 15) % 9;
    for (int i = 0; i < PITCH * (H + 2); i++) {
        int v = (i * 3147 + i / 3) & ((1 << depth) - 1);
        if (unit == 1) ((uint8_t *)source)[i] = v;
        else source[i] = v;
    }
    for (int w = 4; w <= W; w *= 2) for (int h = 4; h <= H; h *= 2)
        for (int rev = 0; rev <= 1; rev++) {
            const int stride = (rev ? -PITCH : PITCH) * unit;
            uint8_t *d = (uint8_t *)destination + ((rev ? h : 1) * PITCH + 3) * unit;
            uint8_t *s = (uint8_t *)source + ((rev ? 1 : h) * PITCH + 2) * unit;
            memset(destination, 0xa7, sizeof(destination));
            dsp->avg(d,stride,refs[0],refs[1],w,h);
            vvci_observe("avg",destination,sizeof(destination));
            for (int den = 0; den <= 7; den++) {
                memset(destination, 0x3a, sizeof(destination));
                dsp->w_avg(d,stride,refs[0],refs[1],w,h,den,9-den*17,den*13-31,den*5-23);
                vvci_observe("weighted",destination,sizeof(destination));
            }
            for (int wi = 0; wi <= 4; wi++) {
                memcpy(destination,source,sizeof(destination));
                dsp->put_ciip(d,stride,w,h,s,-stride,wi);
                vvci_observe("ciip",destination,sizeof(destination));
            }
            for (int dx = -2; dx <= 2; dx++) for (int dy = -1; dy <= 1; dy++) {
                uint8_t *weights = mask + (dx < 0 ? -(w - 1) * dx : 0) + (dy < 0 ? (h - 1) * MPITCH : 0);
                memset(destination, 0x74, sizeof(destination));
                dsp->put_gpm(d,stride,w,h,refs[0],refs[1],weights,dx,dy*MPITCH);
                vvci_observe("gpm",destination,sizeof(destination));
            }
        }
}

static int registered(const VVCInterDSPContext *platform, const VVCInterDSPContext *portable)
{
#define SLOT(f) if (platform->f != portable->f) { fprintf(stderr, "platform replaced " #f "\n"); return 0; }
    SLOT(avg) SLOT(w_avg) SLOT(put_ciip) SLOT(put_gpm)
    SLOT(fetch_samples) SLOT(bdof_fetch_samples) SLOT(apply_prof) SLOT(apply_prof_uni) SLOT(apply_prof_uni_w) SLOT(apply_bdof)
    SLOT(dmvr[0][0]) SLOT(dmvr[0][1]) SLOT(dmvr[1][0]) SLOT(dmvr[1][1]) SLOT(sad)
#undef SLOT
    return 1;
}

int main(int argc, char **argv)
{
    if (argc != 2 || (strcmp(argv[1], "write") && strcmp(argv[1], "compare"))) return 2;
    compare = !strcmp(argv[1], "compare");
    const int flags = av_get_cpu_flags();
    for (int depth = 8; depth <= 12; depth += 2) {
        VVCDSPContext portable, platform;
        av_force_cpu_flags(flags);
        ff_vvc_dsp_init(&platform, depth);
        av_force_cpu_flags(0);
        ff_vvc_dsp_init(&portable, depth);
        if (compare && !registered(&platform.inter,&portable.inter)) return 1;
        blend(&portable.inter,depth);
        vvci_probe_flow(&portable.inter,depth);
        vvci_probe_dmvr(&portable.inter,depth);
    }
    if (compare && getchar() != EOF) return 1;
    fprintf(stderr,"%zu registered inter pixel calls, %zu destination and guard bytes\n",trials,total);
    free(expected);
    return 0;
}
