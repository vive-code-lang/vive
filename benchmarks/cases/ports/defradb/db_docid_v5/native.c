/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#if defined(__x86_64__)
#include <cpuid.h>
#include <immintrin.h>
#include <stdatomic.h>

static __attribute__((target("sha,ssse3,sse4.1")))
void compress(uint8_t *context) {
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

static uint32_t load_word(const uint8_t *p) {
    return (uint32_t)p[0]<<24 | (uint32_t)p[1]<<16 | (uint32_t)p[2]<<8 | p[3];
}

static void store_word(uint8_t *p, uint32_t v) {
    p[0] = v>>24; p[1] = v>>16; p[2] = v>>8; p[3] = v;
}

static uint32x4_t load_group(const uint8_t *p) {
    uint32_t words[4];
    for (unsigned j = 0; j < 4; ++j) words[j] = load_word(p + 4*j);
    return vld1q_u32(words);
}

static void store_group(uint8_t *p, uint32x4_t v) {
    uint32_t words[4];
    vst1q_u32(words, v);
    for (unsigned j = 0; j < 4; ++j) store_word(p + 4*j, words[j]);
}

/* Each group advances ABCD by four rounds. E becomes the previous A
   rotated right by two. Publish the last sixteen schedule words as well. */
static void compress(uint8_t *ctx) {
    const uint32x4_t initial = load_group(ctx);
    const uint32_t initial_e = load_word(ctx+16);
    uint32x4_t abcd = initial, w[4];
    uint32_t e = initial_e;
    for (unsigned i = 0; i < 4; ++i) w[i] = load_group(ctx+28+16*i);
    for (unsigned t = 0; t < 20; ++t) {
        unsigned j = t & 3;
        if (t >= 4) w[j] = vsha1su1q_u32(vsha1su0q_u32(w[j],w[(j+1)&3],w[(j+2)&3]),w[(j+3)&3]);
        uint32_t next_e = vsha1h_u32(vgetq_lane_u32(abcd,0));
        if (t < 5) abcd = vsha1cq_u32(abcd,e,vaddq_u32(w[j],vdupq_n_u32(0x5a827999u)));
        else if (t < 10) abcd = vsha1pq_u32(abcd,e,vaddq_u32(w[j],vdupq_n_u32(0x6ed9eba1u)));
        else if (t < 15) abcd = vsha1mq_u32(abcd,e,vaddq_u32(w[j],vdupq_n_u32(0x8f1bbcdcu)));
        else abcd = vsha1pq_u32(abcd,e,vaddq_u32(w[j],vdupq_n_u32(0xca62c1d6u)));
        e = next_e;
    }
    store_group(ctx, vaddq_u32(initial,abcd));
    store_word(ctx+16, initial_e+e);
    for (unsigned i = 0; i < 4; ++i) store_group(ctx+28+16*i,w[i]);
}
static bool available(void) { return true; }
#endif

bool vive_sha1_native_resident(uint8_t *context, size_t length) {
    (void)length;
#if defined(__x86_64__) || (defined(__aarch64__) && defined(__ARM_FEATURE_SHA2))
    if (available()) { compress(context); return true; }
#else
    (void)context;
#endif
    return false;
}
