/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "sha_words.h"

/* FIPS 180-4 §6.2.2 with the circuit's actual round constants. Publish the
   final schedule once, including when input points into the context. */
static void VV_SHA256_BLOCK(uint8_t *context, const uint32_t *constants,
                            const uint8_t *input, size_t blocks) {
    uint32_t state[8], w[64];
    for (unsigned i = 0; i < 8; ++i) state[i] = vv_sha_read(context + 4*i);
    do {
        uint32_t a = state[0], b = state[1], c = state[2], d = state[3];
        uint32_t e = state[4], f = state[5], g = state[6], h = state[7];
        for (unsigned i = 0; i < 16; ++i) w[i] = vv_sha_read(input + 4*i);
        for (unsigned t = 16; t < 64; ++t) {
            uint32_t x = w[t-15], y = w[t-2];
            w[t] = w[t-16] + (vv_sha_ror(x,7) ^ vv_sha_ror(x,18) ^ (x >> 3)) +
                   w[t-7] + (vv_sha_ror(y,17) ^ vv_sha_ror(y,19) ^ (y >> 10));
        }
        for (unsigned t = 0; t < 64; t += 8) {
            vv_sha256_round(a, b, c, &d, e, f, g, &h, constants[t+0] + w[t+0]);
            vv_sha256_round(h, a, b, &c, d, e, f, &g, constants[t+1] + w[t+1]);
            vv_sha256_round(g, h, a, &b, c, d, e, &f, constants[t+2] + w[t+2]);
            vv_sha256_round(f, g, h, &a, b, c, d, &e, constants[t+3] + w[t+3]);
            vv_sha256_round(e, f, g, &h, a, b, c, &d, constants[t+4] + w[t+4]);
            vv_sha256_round(d, e, f, &g, h, a, b, &c, constants[t+5] + w[t+5]);
            vv_sha256_round(c, d, e, &f, g, h, a, &b, constants[t+6] + w[t+6]);
            vv_sha256_round(b, c, d, &e, f, g, h, &a, constants[t+7] + w[t+7]);
        }
        state[0] += a; state[1] += b; state[2] += c; state[3] += d;
        state[4] += e; state[5] += f; state[6] += g; state[7] += h;
        input += 64;
    } while (--blocks);
    for (unsigned i = 0; i < 8; ++i) vv_sha_write(context + 4*i, state[i]);
    for (unsigned i = 0; i < 16; ++i) vv_sha_write(context + 40 + 4*i, w[48+i]);
}
