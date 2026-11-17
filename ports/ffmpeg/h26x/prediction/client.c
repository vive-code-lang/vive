/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "libavcodec/codec_id.h"
#include "libavcodec/h264pred.h"
#include "libavutil/cpu.h"

void stock_h264_pred_init(H264PredContext *, int, int, int);

static int present(const H264PredContext *h, int group, int slot)
{
    if (group == 4) return !!h->pred4x4[slot];
    if (group == 8) return !!h->pred8x8[slot];
    return !!h->pred16x16[slot];
}

static void predict(const H264PredContext *h, int group, int slot,
                    uint8_t *dst, const uint8_t *right, int stride)
{
    if (group == 4) h->pred4x4[slot](dst, right, stride);
    else if (group == 8) h->pred8x8[slot](dst, stride);
    else h->pred16x16[slot](dst, stride);
}

int main(void)
{
    const int codecs[] = { AV_CODEC_ID_H264, AV_CODEC_ID_SVQ3, AV_CODEC_ID_RV30,
                           AV_CODEC_ID_RV40, AV_CODEC_ID_VP7, AV_CODEC_ID_VP8 };
    const struct { int side, count; } groups[] = { {4,15}, {8,11}, {16,9} };
    uint32_t random = 264241;
    unsigned blocks = 0, absent = 0;
    av_force_cpu_flags(0);
    for (unsigned c = 0; c < sizeof(codecs)/sizeof(codecs[0]); c++) {
        for (int chroma = 0; chroma < 4; chroma++) {
            H264PredContext stock = {0}, checked = {0};
            stock_h264_pred_init(&stock, codecs[c], 8, chroma);
            ff_h264_pred_init(&checked, codecs[c], 8, chroma);
            for (unsigned group = 0; group < sizeof(groups)/sizeof(groups[0]); group++) {
                const int side = groups[group].side;
                for (int mode = 0; mode < groups[group].count; mode++) {
                    if (present(&stock, side, mode) != present(&checked, side, mode)) {
                        fprintf(stderr, "callback presence %d/%d/%d/%d\n", codecs[c], chroma, side, mode);
                        return 1;
                    }
                    if (!present(&stock, side, mode)) { absent++; continue; }
                    for (int trial = 0; trial < 24; trial++) {
                        _Alignas(64) uint8_t a[4096], b[4096];
                        int stride = trial & 1 ? 64 : -64;
                        uint8_t *dst_a = a + 2048, *dst_b = b + 2048;
                        for (unsigned i = 0; i < sizeof(a); i++) {
                            random = random * 1664525U + 1013904223U;
                            a[i] = random >> 24;
                        }
                        memcpy(b, a, sizeof(a));
                        int edge = trial % 3 == 0 ? -1952 : trial % 3 == 1 ? -stride + 4 : 0;
                        predict(&stock, side, mode, dst_a, dst_a + edge, stride);
                        predict(&checked, side, mode, dst_b, dst_b + edge, stride);
                        if (memcmp(a, b, sizeof(a))) {
                            fprintf(stderr, "pixels %d/%d/%d/%d, stride %d, edge %d\n",
                                    codecs[c], chroma, side, mode, stride, edge);
                            return 1;
                        }
                        blocks++;
                    }
                }
            }
        }
    }
    printf("%u matching whole buffers, %u untouched callback slots\n", blocks, absent);
    return 0;
}
