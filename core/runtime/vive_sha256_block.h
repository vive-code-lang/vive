/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <cpuid.h>
#include <immintrin.h>
#include <stdatomic.h>

/* FIPS 180-4 section 6.2.2. The checked trace accepts big-endian words
   in the first 104 bytes. Bytes 32..39 hold the caller's count. */
static __attribute__((target("sha,ssse3,sse4.1")))
void VV_SHA256_BLOCK(uint8_t *context, const uint32_t *constants) {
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
    const __m128i initial_abef = abef, initial_cdgh = cdgh;
    __m128i msg[4];
    for (unsigned i = 0; i < 4; ++i) {
        (memcpy)(&msg[i], context + 40 + 16*i, sizeof msg[i]);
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

    const __m128i feba = _mm_shuffle_epi32(_mm_add_epi32(abef, initial_abef), 0x1b);
    const __m128i dchg = _mm_shuffle_epi32(_mm_add_epi32(cdgh, initial_cdgh), 0xb1);
    abcd = _mm_shuffle_epi8(_mm_blend_epi16(feba, dchg, 0xf0), flip);
    efgh = _mm_shuffle_epi8(_mm_alignr_epi8(dchg, feba, 8), flip);
    (memcpy)(context, &abcd, sizeof abcd);
    (memcpy)(context + 16, &efgh, sizeof efgh);
    for (unsigned i = 0; i < 4; ++i) {
        msg[i] = _mm_shuffle_epi8(msg[i], flip);
        (memcpy)(context + 40 + 16*i, &msg[i], sizeof msg[i]);
    }
}

static inline bool VV_SHA256_TRY(uint8_t *context, const uint32_t *constants) {
    static _Atomic unsigned char feature;
    unsigned char state = atomic_load_explicit(&feature, memory_order_relaxed);
    if (state == 0) {
        unsigned a, b, c, d;
        bool available = __get_cpuid(1, &a, &b, &c, &d) && (c & bit_SSSE3) && (c & bit_SSE4_1) &&
                         __get_cpuid_count(7, 0, &a, &b, &c, &d) && (b & bit_SHA);
        state = available ? 2 : 1;
        atomic_store_explicit(&feature, state, memory_order_relaxed);
    }
    if (state == 1) return false;
    VV_SHA256_BLOCK(context, constants);
    return true;
}

