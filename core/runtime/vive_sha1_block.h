/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "sha_words.h"

/* FIPS 180-4 §6.1.3. The final sixteen schedule words are observable. */
static void VV_SHA1_BLOCK(uint8_t *context) {
    uint32_t state[5], w[80];
    for (unsigned i = 0; i < 5; ++i) state[i] = vv_sha_read(context + 4*i);
    for (unsigned i = 0; i < 16; ++i) w[i] = vv_sha_read(context + 28 + 4*i);
    for (unsigned t = 16; t < 80; ++t)
        w[t] = vv_sha_ror(w[t-3] ^ w[t-8] ^ w[t-14] ^ w[t-16], 31);
    uint32_t a = state[0], b = state[1], c = state[2], d = state[3], e = state[4];
    /* Each phase has a fixed boolean function and constant. */
    unsigned t = 0;
#define VV_SHA1_PHASE(stop, f, k) do { \
    for (; t < (stop); ++t) { \
        uint32_t next = vv_sha_ror(a, 27) + (f) + e + (k) + w[t]; \
        e = d; d = c; c = vv_sha_ror(b, 2); b = a; a = next; \
    } \
} while (0)
    VV_SHA1_PHASE(20, d ^ (b & (c ^ d)), 0x5a827999u);
    VV_SHA1_PHASE(40, b ^ c ^ d, 0x6ed9eba1u);
    VV_SHA1_PHASE(60, (b & c) | (d & (b | c)), 0x8f1bbcdcu);
    VV_SHA1_PHASE(80, b ^ c ^ d, 0xca62c1d6u);
#undef VV_SHA1_PHASE
    uint32_t out[5] = {a,b,c,d,e};
    for (unsigned i = 0; i < 5; ++i) vv_sha_write(context + 4*i, state[i] + out[i]);
    for (unsigned i = 0; i < 16; ++i) vv_sha_write(context + 28 + 4*i, w[64+i]);
}
