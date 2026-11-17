/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdio.h>
#include "config.h"
#include "config_components.h"
#include "libavcodec/avcodec.h"
#include "libavcodec/me_cmp.h"
#include "libavcodec/mpegvideoenc.h"
#include "libavutil/cpu.h"
#include "libavutil/log.h"
#include "libavutil/mem_internal.h"

static uint32_t random_word(uint32_t *state)
{
    *state = *state * 1664525u + 1013904223u;
    return *state;
}

static void blocks(uint8_t *a, uint8_t *b, int16_t *coefficients, unsigned seed)
{
    uint32_t state = 127 + seed;
    for (int i = 0; i < 32 * 20; i++) {
        int x = i % 32, y = i / 32;
        unsigned bit = (x & y) & 7;
        bit = ((bit >> 2) ^ (bit >> 1) ^ bit) & 1;
        a[i] = seed ? random_word(&state) >> 24 : bit * 255;
        b[i] = seed ? random_word(&state) >> 24 : (1 - bit) * 255;
    }
    for (int i = 0; i < 64; i++)
        coefficients[i] = seed ? (int16_t)random_word(&state) : INT16_MIN;
}

static void selection(const MECmpContext *bank)
{
    me_cmp_func out[6];
    for (int encoder = 0; encoder <= 1; encoder++) {
        for (int flags = -17; flags <= 0x110; flags++) {
            for (int k = 0; k < 6; k++)
                out[k] = bank->sad[0];
            int result = ff_set_cmp(bank, out, flags, encoder);
            unsigned shape = 0;
            for (int k = 0; k < 6; k++)
                shape = shape * 3 + (!out[k] ? 0 : out[k] == bank->sad[0] ? 1 : 2);
            printf("select %d %d %d %u\n", encoder, flags, result, shape);
        }
    }
}

static void scores(MECmpContext *c, AVCodecContext *av)
{
    DECLARE_ALIGNED(32, uint8_t, left)[32 * 20], right[32 * 20];
    DECLARE_ALIGNED(32, int16_t, coefficients)[64];
    MPVEncContext ctx = {0};
    ctx.c.avctx = av;
    for (unsigned seed = 0; seed < 24; seed++) {
        blocks(left, right, coefficients, seed);
        printf("coeff %u %d\n", seed, c->sum_abs_dctelem(coefficients));
        for (int direction = -1; direction <= 1; direction += 2) {
            int stride = 32 * direction, base = direction < 0 ? 18 * 32 : 0;
            const uint8_t *a = left + base, *b = right + base + seed % 4;
            for (int slot = 0; slot < 3; slot++) {
                int w = 16 >> slot;
                for (int h = w / 2; h <= 16 && h <= 2 * w; h *= 2) {
                    me_cmp_func modes[] = {c->sse[slot], c->sad[slot], c->median_sad[slot],
                        c->vsad[slot], c->vsse[slot], c->nsse[slot], c->hadamard8_diff[slot],
                        slot < 2 ? c->vsad[4 + slot] : NULL, slot < 2 ? c->vsse[4 + slot] : NULL,
                        slot < 2 ? c->hadamard8_diff[4 + slot] : NULL};
                    av->nsse_weight = (int)(seed % 19) - 3;
                    for (unsigned i = 0; i < sizeof(modes)/sizeof(*modes); i++) {
                        if (modes[i]) {
                            int score = modes[i](seed % 2 ? &ctx : NULL, a, b, stride, h);
                            printf("score %u %d %d %d %u %d\n", seed, direction, w, h, i, score);
                        }
                    }
                    if (slot == 2)
                        continue;
                    for (int mode = 0; mode < 4; mode++) {
                        int score = c->pix_abs[slot][mode](NULL, a, b, stride, h);
                        printf("half %u %d %d %d %d %d\n", seed, direction, w, h, mode, score);
                    }
                }
            }
        }
    }
}

int main(void)
{
    int native_flags = av_get_cpu_flags();
    av_log_set_level(AV_LOG_QUIET);
    for (int native = 0; native <= 1; native++) {
        av_force_cpu_flags(native ? native_flags : 0);
        for (int exact = 0; exact <= 1; exact++) {
            AVCodecContext av = {0};
            av.codec_id = AV_CODEC_ID_MPEG2VIDEO;
            av.flags = exact ? AV_CODEC_FLAG_BITEXACT : 0;
            MECmpContext bank;
            ff_me_cmp_init(&bank, &av);
            printf("mode %d %d\n", native, exact);
            selection(&bank);
            scores(&bank, &av);
        }
    }
    return 0;
}
