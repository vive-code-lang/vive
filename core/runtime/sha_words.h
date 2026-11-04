/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */

static inline uint32_t VV_SHA_READ(const uint8_t *p) {
    return (uint32_t)p[0] << 24 | (uint32_t)p[1] << 16 | (uint32_t)p[2] << 8 | p[3];
}

static inline void VV_SHA_WRITE(uint8_t *p, uint32_t x) {
    p[0] = (uint8_t)(x >> 24); p[1] = (uint8_t)(x >> 16);
    p[2] = (uint8_t)(x >> 8);  p[3] = (uint8_t)x;
}

static inline uint32_t VV_SHA_ROR(uint32_t x, unsigned n) {
    return x >> n | x << (32 - n);
}
static inline void VV_SHA256_ROUND(uint32_t a, uint32_t b, uint32_t c, uint32_t *d,
                                   uint32_t e, uint32_t f, uint32_t g, uint32_t *h, uint32_t wk) {
    uint32_t s1 = VV_SHA_ROR(e,6) ^ VV_SHA_ROR(e,11) ^ VV_SHA_ROR(e,25);
    uint32_t s0 = VV_SHA_ROR(a,2) ^ VV_SHA_ROR(a,13) ^ VV_SHA_ROR(a,22);
    uint32_t t1 = *h + s1 + (g ^ (e & (f ^ g))) + wk;
    *d += t1;
    *h = t1 + s0 + ((a & b) | (c & (a | b)));
}

