/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "config.h"
#include "libavutil/cpu.h"
#include "libavutil/mem.h"
#include "libavcodec/mpegvideo.h"
#include "libavcodec/mpegvideo_unquantize.h"

typedef void (*Quant)(const MPVContext *, int16_t *, int, int);

int main(void)
{
    MPVContext *s = av_mallocz(sizeof(*s));
    uint8_t order[64], perm[64];
    const int ends[] = { -1, 0, 1, 5, 32, 62, 63 };
    for (int i = 0; i < 64; i++) {
        order[i] = (13 * i) % 64;
        perm[i] = (9 * i) % 64;
        s->intra_matrix[i] = 1 + (19 * i) % 255;
        s->inter_matrix[i] = 1 + (43 * i) % 255;
    }
    s->y_dc_scale = 8;
    s->c_dc_scale = 3;
    ff_init_scantable(perm, &s->intra_scantable, order);
    ff_init_scantable(order, &s->inter_scantable, perm);
    fwrite(s->intra_scantable.permutated, 1, 64, stdout);
    fwrite(s->intra_scantable.raster_end, 1, 64, stdout);
    for (int cpu = 0; cpu < 2; cpu++) {
        av_force_cpu_flags(cpu ? -1 : 0);
        for (int flags = 0; flags < 16; flags++) {
            MPVUnquantDSPContext dsp;
            int bitexact = flags & 1;
            s->q_scale_type = (flags >> 1) & 1;
            s->ac_pred = (flags >> 2) & 1;
            s->h263_aic = flags >> 3;
            ff_mpv_unquantize_init(&dsp, bitexact, s->q_scale_type);
            Quant ops[] = { dsp.dct_unquantize_mpeg1_intra, dsp.dct_unquantize_mpeg1_inter,
                            dsp.dct_unquantize_mpeg2_intra, dsp.dct_unquantize_mpeg2_inter,
                            dsp.dct_unquantize_h263_intra, dsp.dct_unquantize_h263_inter };
            for (int op = 0; op < 6; op++)
                for (int e = op >= 4; e < 7; e++)
                    for (int q = 1; q <= 31; q++) {
                        _Alignas(32) int16_t block[64];
                        int n = (q + e) % 12;
                        s->block_last_index[n] = ends[e];
                        for (int i = 0; i < 64; i++)
                            block[i] = i % 6 ? ((13 * i * q + flags) % 127) - 63 : 0;
                        ops[op](s, block, n, q);
                        if (fwrite(block, sizeof(block), 1, stdout) != 1)
                            return 1;
                    }
        }
    }
    av_free(s);
    return 0;
}
