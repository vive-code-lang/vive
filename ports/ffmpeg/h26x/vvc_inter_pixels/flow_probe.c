/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <string.h>
#include "probe.h"

enum { PITCH = 128, OPTICAL = 16, IMAGE_PITCH = 37 };
static int16_t refs[2][PITCH * (OPTICAL + 3)], out[PITCH * (OPTICAL + 3)];
static uint16_t image[IMAGE_PITCH * (OPTICAL + 4)], dst[IMAGE_PITCH * (OPTICAL + 4)];
static int16_t dx[16], dy[16];
static uint32_t prng = 0x9ef90ca1;

static uint32_t random_word(void)
{
    prng ^= prng << 13; prng ^= prng >> 17; prng ^= prng << 5;
    return prng;
}

void vvci_probe_flow(const VVCInterDSPContext *inter, int depth)
{
    unsigned mask = (1u << depth) - 1;
    int unit = depth == 8 ? 1 : 2;
    for (int pat = 0; pat < 4; pat++) {
        for (int i = 0; i < IMAGE_PITCH * (OPTICAL + 4); i++) {
            uint16_t v = (pat == 0 ? (i & 1) * mask : pat == 1 ? i * 23 : random_word()) & mask;
            if (unit == 1) ((uint8_t *)image)[i] = v;
            else image[i] = v;
        }
        for (unsigned i = 0; i < sizeof(refs[0]) / sizeof(refs[0][0]); i++)
            for (int k = 0; k < 2; k++)
                refs[k][i] = pat == 0 ? 8192 : pat == 1 ? ((i + k) & 1) * 16383 :
                             pat == 2 ? (int)((i * (k + 9)) % 16000) - 500 : (int)(random_word() % 24576) - 4096;
        for (int i = 0; i < 16; i++) {
            dx[i] = pat == 3 ? (random_word() % 513) - 256 : i % 3 - 1;
            dy[i] = pat == 3 ? (random_word() % 513) - 256 : 1 - (i + 1) % 3;
        }
        for (int rev = 0; rev < 2; rev++) {
            int stride = rev ? -IMAGE_PITCH : IMAGE_PITCH;
            for (int w = 4; w <= OPTICAL; w += 4) for (int h = 4; h <= OPTICAL; h += 4) {
                uint8_t *input = (uint8_t *)image + ((rev ? h + 1 : 1) * IMAGE_PITCH + 1) * unit;
                uint8_t *pic = (uint8_t *)dst + ((rev ? h : 1) * IMAGE_PITCH + 1) * unit;
                for (int xf = 0; xf <= 15; xf += 5) for (int yf = 0; yf <= 15; yf += 5) {
                    memset(out, 0xa7, sizeof(out));
                    inter->bdof_fetch_samples(out + PITCH + 1, input, stride * unit, xf, yf, w, h);
                    vvci_observe("bdof-fetch", out, sizeof(out));
                    if (w == 4 && h == 4) {
                        memset(out, 0xa7, sizeof(out));
                        inter->fetch_samples(out + PITCH + 1, input, stride * unit, xf, yf);
                        vvci_observe("prof-fetch", out, sizeof(out));
                    }
                }
                memset(dst, 0x39, sizeof(dst));
                inter->apply_bdof(pic, stride * unit, refs[0] + PITCH + 1, refs[1] + PITCH + 1, w, h);
                vvci_observe("bdof", dst, sizeof(dst));
                if (w != 4 || h != 4) continue;
                memset(out, 0xa7, sizeof(out));
                inter->apply_prof(out + PITCH + 1, refs[0] + PITCH + 1, dx, dy);
                vvci_observe("prof", out, sizeof(out));
                memcpy(out, refs[0], sizeof(out));
                inter->apply_prof(out + PITCH + 1, out + PITCH + 1, dx, dy);
                vvci_observe("prof-in-place", out, sizeof(out));
                memset(dst, 0x39, sizeof(dst));
                inter->apply_prof_uni(pic, stride * unit, refs[0] + PITCH + 1, dx, dy);
                vvci_observe("prof-uni", dst, sizeof(dst));
                for (int den = 0; den <= 7; den++)
                    for (int sign = -1; sign <= 1; sign++) {
                        memset(dst, 0x39, sizeof(dst));
                        inter->apply_prof_uni_w(pic, stride * unit, refs[0] + PITCH + 1, dx, dy,
                                               den, sign * (1 + den * 13), -sign * 33);
                        vvci_observe("prof-weight", dst, sizeof(dst));
                    }
            }
        }
    }
}
