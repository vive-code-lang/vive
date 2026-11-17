/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "stock_window.inc"
#include "window_adapter.h"

static uint32_t state = 0x17bf098e;
static uint32_t next(void)
{
    state ^= state << 13;
    state ^= state >> 17;
    return state ^= state << 5;
}

static void waveform(float *samples, unsigned count, int frame)
{
    unsigned impulse = next() % count;
    for (unsigned i = 0; i < count; i++) {
        float noise = (float)(int32_t)next() * 0x1p-31f;
        switch (frame % 8) {
        case 0: samples[i] = 0; break;
        case 1: samples[i] = i == impulse ? 1.0f : 0; break;
        case 2: samples[i] = i > impulse ? noise : 0; break;
        case 3: samples[i] = (i & 1 ? -1.0f : 1.0f) * (i / 93 % 3 ? 0.05f : 0.9f); break;
        case 4: samples[i] = (i & 8) ? 0.03f : 0.008f; break;
        case 5: samples[i] = (i / 65) % 4 == 1 ? noise : 0.01f * noise; break;
        case 6: samples[i] = i == impulse ? -0.000034f : 0; break;
        default: samples[i] = noise; break;
        }
    }
}

int main(void)
{
    AacPsyChannel c[2];
    AacPsyContext p[2] = {{.ch = &c[0]}, {.ch = &c[1]}};
    FFPsyContext ctx[2] = {{.model_priv_data = &p[0]}, {.model_priv_data = &p[1]}};
    float audio[AAC_BLOCK_SIZE_LONG + AAC_BLOCK_SIZE_SHORT/4];
    unsigned calls = 0, transitions[4] = {0}, flushes = 0;
    for (int trial = 0; trial < 240; trial++) {
        memset(c, 0, sizeof(c));
        int prev = next() & 3;
        c[0].next_window_seq = next() & 3;
        c[0].prev_attack = next() % 3;
        c[0].next_grouping = next();
        c[0].next_attack0_zero = next() & 1;
        c[0].attack_threshold = (1 + next() % 478) * 0.03125f;
        for (int i=0; i<16; i++)
            c[0].prev_energy_subshort[i] = (1 + next() % 35000) * 0.5f;
        c[1] = c[0];
        for (int frame = 0; frame < 7; frame++) {
            waveform(audio, FF_ARRAY_ELEMS(audio), trial + frame);
            const float *la = (next() % 7 == 0) ? NULL : audio;
            FFPsyWindowInfo stock = original_window(&ctx[0], NULL, la, 0, prev);
            FFPsyWindowInfo checked = psy_lame_window(&ctx[1], NULL, la, 0, prev);
            if (memcmp(&stock, &checked, sizeof(stock)) || memcmp(&c[0], &c[1], sizeof(c[0]))) {
                fprintf(stderr,"trial %d frame %d lookahead %d: old/current type %d/%d, "
                        "grouping %d/%d, attack %d/%d, hold %d/%d\n", trial, frame, !!la,
                        stock.window_type[0], checked.window_type[0], c[0].next_grouping, c[1].next_grouping,
                        c[0].prev_attack, c[1].prev_attack, c[0].next_attack0_zero, c[1].next_attack0_zero);
                for (int i=0; i<16; i++)
                    if (c[0].prev_energy_subshort[i] != c[1].prev_energy_subshort[i])
                        fprintf(stderr, "peak %d: %a vs %a\n",i,c[0].prev_energy_subshort[i],c[1].prev_energy_subshort[i]);
                return 1;
            }
            prev = stock.window_type[0];
            transitions[prev]++;
            flushes += !la;
            calls++;
        }
    }
    printf("%u window calls matched including %u without lookahead; sequence counts %u/%u/%u/%u\n",
           calls,flushes,transitions[0],transitions[1],transitions[2],transitions[3]);
    return 0;
}
