// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

// FIPS 180-4, section 4.2.2.
const uint32_t vive_sha256_k[64] = {
    0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
    0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
    0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
    0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
    0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
    0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
    0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
    0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2
};

#if defined(__x86_64__)
#include <cpuid.h>
#include <immintrin.h>
#include <stdatomic.h>

/* FIPS 180-4 section 6.2.2. Process at least one full block. The caller can
   observe the last message schedule in context and the count at bytes 32..39. */
static __attribute__((target("sha,ssse3,sse4.1")))
void compress_blocks(uint8_t *context, const uint32_t *constants,
                     const uint8_t *input, size_t blocks) {
    const __m128i flip = _mm_setr_epi8(3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8, 15, 14, 13, 12);
    __m128i abcd, efgh;
    (memcpy)(&abcd, context, sizeof abcd);
    (memcpy)(&efgh, context + 16, sizeof efgh);
    abcd = _mm_shuffle_epi8(abcd, flip);
    efgh = _mm_shuffle_epi8(efgh, flip);
    const __m128i cdab = _mm_shuffle_epi32(abcd, 0xb1);
    const __m128i hgfe = _mm_shuffle_epi32(efgh, 0x1b);
    __m128i abef = _mm_alignr_epi8(cdab, hgfe, 8);
    __m128i cdgh = _mm_blend_epi16(hgfe, cdab, 0xf0);
    __m128i msg[4];
    do {
        const __m128i initial_abef = abef, initial_cdgh = cdgh;
        for (unsigned i = 0; i < 4; ++i) {
            (memcpy)(&msg[i], input + 16*i, sizeof msg[i]);
            msg[i] = _mm_shuffle_epi8(msg[i], flip);
        }

        #pragma clang loop unroll(full)
        for (unsigned group = 0; group < 16; ++group) {
            const unsigned i = group & 3;
            if (group >= 4) {
                const __m128i last = msg[(i+3)&3];
                __m128i next = _mm_sha256msg1_epu32(msg[i], msg[(i+1)&3]);
                next = _mm_add_epi32(next, _mm_alignr_epi8(last, msg[(i+2)&3], 4));
                msg[i] = _mm_sha256msg2_epu32(next, last);
            }
            __m128i k;
            (memcpy)(&k, constants + 4*group, sizeof k);
            const __m128i wk = _mm_add_epi32(msg[i], k);
            cdgh = _mm_sha256rnds2_epu32(cdgh, abef, wk);
            abef = _mm_sha256rnds2_epu32(abef, cdgh, _mm_shuffle_epi32(wk, 0x0e));
        }
        abef = _mm_add_epi32(abef, initial_abef);
        cdgh = _mm_add_epi32(cdgh, initial_cdgh);
        input += 64;
    } while (--blocks);

    const __m128i feba = _mm_shuffle_epi32(abef, 0x1b);
    const __m128i dchg = _mm_shuffle_epi32(cdgh, 0xb1);
    abcd = _mm_shuffle_epi8(_mm_blend_epi16(feba, dchg, 0xf0), flip);
    efgh = _mm_shuffle_epi8(_mm_alignr_epi8(dchg, feba, 8), flip);
    (memcpy)(context, &abcd, sizeof abcd);
    (memcpy)(context + 16, &efgh, sizeof efgh);
    for (unsigned i = 0; i < 4; ++i) {
        msg[i] = _mm_shuffle_epi8(msg[i], flip);
        (memcpy)(context + 40 + 16*i, &msg[i], sizeof msg[i]);
    }
}

static bool available(void) {
    static _Atomic unsigned char feature;
    unsigned char state = atomic_load_explicit(&feature, memory_order_relaxed);
    if (state == 0) {
        unsigned a, b, c, d;
        bool available = __get_cpuid(1, &a, &b, &c, &d) && (c & bit_SSSE3) && (c & bit_SSE4_1) &&
                         __get_cpuid_count(7, 0, &a, &b, &c, &d) && (b & bit_SHA);
        state = available ? 2 : 1;
        atomic_store_explicit(&feature, state, memory_order_relaxed);
    }
    return state == 2;
}
#elif defined(__aarch64__) && defined(__ARM_FEATURE_SHA2)
#include <arm_neon.h>

static uint32x4_t read_be(const uint8_t *p) {
    uint32_t words[4];
    for (unsigned i = 0; i < 4; ++i, p += 4)
        words[i] = (uint32_t)p[0]<<24 | (uint32_t)p[1]<<16 | (uint32_t)p[2]<<8 | p[3];
    return vld1q_u32(words);
}

static void write_be(uint8_t *p, uint32x4_t x) {
    uint32_t words[4];
    vst1q_u32(words, x);
    for (unsigned i = 0; i < 4; ++i, p += 4) {
        uint32_t v = words[i];
        p[0] = v>>24; p[1] = v>>16; p[2] = v>>8; p[3] = v;
    }
}

static void compress_blocks(uint8_t *ctx, const uint32_t *k, const uint8_t *src, size_t n) {
    uint32x4_t abcd = read_be(ctx), efgh = read_be(ctx+16), w[4];
    do {
        uint32x4_t a = abcd, e = efgh;
        for (unsigned j = 0; j < 4; ++j) w[j] = read_be(src+16*j);
        for (unsigned t = 0; t < 16; ++t) {
            unsigned j = t & 3;
            if (t >= 4)
                w[j] = vsha256su1q_u32(vsha256su0q_u32(w[j], w[(j+1)&3]), w[(j+2)&3], w[(j+3)&3]);
            uint32x4_t wk = vaddq_u32(w[j], vld1q_u32(k+4*t)), prev = a;
            a = vsha256hq_u32(a,e,wk);
            e = vsha256h2q_u32(e,prev,wk);
        }
        abcd = vaddq_u32(abcd,a);
        efgh = vaddq_u32(efgh,e);
        src += 64;
    } while (--n);
    write_be(ctx, abcd); write_be(ctx+16, efgh);
    for (unsigned j = 0; j < 4; ++j) write_be(ctx+40+16*j, w[j]);
}
static bool available(void) { return true; }
#endif

/* Core passes one fitted 104-byte context and a nonempty whole-block input.
   Refusal leaves both borrows untouched so the checked code can resume. */
bool vive_sha256_native_blocks(uint8_t *context, size_t context_len,
                               const uint8_t *input, size_t input_len) {
#if defined(__x86_64__) || (defined(__aarch64__) && defined(__ARM_FEATURE_SHA2))
    (void)context_len;
    if (!available()) return false;
    compress_blocks(context, vive_sha256_k, input, input_len / 64);
    return true;
#else
    (void)context; (void)context_len; (void)input; (void)input_len;
    return false;
#endif
}

/* The padded schedule is inside the context, so the foreign interface takes
   one exclusive borrow. Each block reads the complete input before publishing. */
bool vive_sha256_native_resident(uint8_t *context, size_t context_len) {
    return vive_sha256_native_blocks(context, context_len, context + 40, 64);
}
