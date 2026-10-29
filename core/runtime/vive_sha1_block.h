/* Included only for Clang x86-64 speed builds. The caller checks that the
   entire 92-byte context is present before attempting this replacement. */
#include <cpuid.h>
#include <immintrin.h>
#include <stdatomic.h>
#include <stdint.h>
#include <string.h>

static __attribute__((target("sha,ssse3,sse4.1")))
void VV_SHA1_BLOCK(uint8_t *context) {
    /* Each instruction consumes four SHA-1 words, earliest word in lane 3. */
    const __m128i reverse = _mm_set_epi8(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15);
    __m128i initial;
    (memcpy)(&initial, context, sizeof initial);
    initial = _mm_shuffle_epi8(initial, reverse);
    uint32_t e;
    (memcpy)(&e, context + 16, sizeof e);
    const __m128i initial_e = _mm_set_epi32((int)__builtin_bswap32(e), 0, 0, 0);
    __m128i state = initial;
    __m128i previous = initial_e;
    __m128i ring[4];
    for (unsigned j = 0; j < 4; ++j) {
        __m128i input;
        (memcpy)(&input, context + 28 + 16*j, sizeof input);
        ring[j] = _mm_shuffle_epi8(input, reverse);
    }
    /* Unrolling keeps the ring in registers and resolves the phase immediate
       on each round instruction. The final ring is observable in Vive. */
#pragma clang loop unroll(full)
    for (unsigned group = 0; group < 20; ++group) {
        const unsigned j = group % 4;
        if (group >= 4) {
            const __m128i mixed = _mm_sha1msg1_epu32(ring[j], ring[(j+1)%4]);
            ring[j] = _mm_sha1msg2_epu32(_mm_xor_si128(mixed, ring[(j+2)%4]), ring[(j+3)%4]);
        }
        const __m128i wk = group == 0 ? _mm_add_epi32(initial_e, ring[j])
                                      : _mm_sha1nexte_epu32(previous, ring[j]);
        previous = state;
        if (group < 5) state = _mm_sha1rnds4_epu32(state, wk, 0);
        else if (group < 10) state = _mm_sha1rnds4_epu32(state, wk, 1);
        else if (group < 15) state = _mm_sha1rnds4_epu32(state, wk, 2);
        else state = _mm_sha1rnds4_epu32(state, wk, 3);
    }
    state = _mm_shuffle_epi8(_mm_add_epi32(state, initial), reverse);
    e = __builtin_bswap32((uint32_t)_mm_extract_epi32(_mm_sha1nexte_epu32(previous, initial_e), 3));
    (memcpy)(context, &state, sizeof state);
    (memcpy)(context + 16, &e, sizeof e);
    for (unsigned j = 0; j < 4; ++j) {
        const __m128i words = _mm_shuffle_epi8(ring[j], reverse);
        (memcpy)(context + 28 + 16*j, &words, sizeof words);
    }
}

static inline bool VV_SHA1_TRY(uint8_t *context) {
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
    VV_SHA1_BLOCK(context);
    return true;
}
