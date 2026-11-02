#include "values.h"
#include <string.h>
#include "ieee.h"



static inline bool vv_p_0(const vv_bytes a0, const vv_bytes a1, const vv_mutbytes a2, uint64_t a3, uint64_t a4);

static inline bool vv_p_0(const vv_bytes a0, const vv_bytes a1, const vv_mutbytes a2, uint64_t a3, uint64_t a4) {
  uint64_t s5;
  uint64_t s6;
  uint64_t s7;
  uint64_t s8;
  uint64_t s9;
  uint64_t s10;
  uint32_t s11;
  uint32_t s12;
  uint64_t s13;
  uint64_t s14;
  uint64_t s15;
  uint64_t s16;
  uint64_t s17;
  uint32_t s18;
  goto L0;
L0: s5 = UINT64_C(0); goto L1;
L1: s7 = UINT64_C(0); goto L2;
L2: s8 = UINT64_C(0); goto L3;
L3: 
#if defined(__x86_64__) && defined(__SSE2__) && defined(__OPTIMIZE__) && !defined(__OPTIMIZE_SIZE__) && (defined(__clang__) || __GNUC__ >= 12)
if (a3 == UINT64_C(1) && s5 < a4 && (a4 - s5) > UINT64_C(4) && s8 <= a2.len && (a4 - s5) <= (a2.len - s8) / UINT64_C(4) && a0.len >= UINT64_C(4) && s7 <= a1.len && (a4 - s5) <= (a1.len - s7) / UINT64_C(4)) {
typedef float vv_f4 __attribute__((vector_size(16)));
typedef double vv_d4 __attribute__((vector_size(32)));
typedef uint32_t vv_u4 __attribute__((vector_size(16)));
const vv_d4 vv_seed = (vv_d4){vv_ieee_f64(UINT64_C(0)), vv_ieee_f64(UINT64_C(0)), vv_ieee_f64(UINT64_C(0)), vv_ieee_f64(UINT64_C(0))};
float vv_q_0_0_word;
(memcpy)(&vv_q_0_0_word, a0.data + 0, 4);
const vv_f4 vv_q_0_0 = (vv_f4){vv_q_0_0_word, vv_q_0_0_word, vv_q_0_0_word, vv_q_0_0_word};
do {
vv_f4 vv_m7_1_0;
(memcpy)(&vv_m7_1_0, a1.data + s7, 16);
const vv_f4 vv_c0_1 = vv_q_0_0;
const vv_f4 vv_c0_2 = vv_m7_1_0;
const vv_d4 vv_c0_3 = __builtin_convertvector(vv_c0_1, vv_d4);
const vv_d4 vv_c0_4 = __builtin_convertvector(vv_c0_2, vv_d4);
const vv_d4 vv_c0_5 = vv_c0_3 - vv_c0_4;
const vv_d4 vv_c0_6 = vv_c0_5 * vv_c0_5;
const vv_d4 vv_c0_7 = vv_seed + vv_c0_6;
const vv_f4 vv_result = __builtin_convertvector(vv_c0_7, vv_f4);
vv_u4 vv_bits;
(memcpy)(&vv_bits, &vv_result, 16);
if ((vv_bits[0] & UINT32_C(2147483647)) > UINT64_C(2139095040) || (vv_bits[1] & UINT32_C(2147483647)) > UINT64_C(2139095040) || (vv_bits[2] & UINT32_C(2147483647)) > UINT64_C(2139095040) || (vv_bits[3] & UINT32_C(2147483647)) > UINT64_C(2139095040)) { break; }
(memcpy)(a2.data + s8, &vv_result, 16);
s7 += UINT64_C(16);
s8 += UINT64_C(16);
s5 += UINT64_C(4);
} while ((a4 - s5) > UINT64_C(4));
}
if (a3 == UINT64_C(2) && s5 < a4 && (a4 - s5) > UINT64_C(4) && s8 <= a2.len && (a4 - s5) <= (a2.len - s8) / UINT64_C(4) && a0.len >= UINT64_C(8) && s7 <= a1.len && (a4 - s5) <= (a1.len - s7) / UINT64_C(8)) {
typedef float vv_f4 __attribute__((vector_size(16)));
typedef double vv_d4 __attribute__((vector_size(32)));
typedef uint32_t vv_u4 __attribute__((vector_size(16)));
const vv_d4 vv_seed = (vv_d4){vv_ieee_f64(UINT64_C(0)), vv_ieee_f64(UINT64_C(0)), vv_ieee_f64(UINT64_C(0)), vv_ieee_f64(UINT64_C(0))};
float vv_q_0_0_word;
(memcpy)(&vv_q_0_0_word, a0.data + 0, 4);
const vv_f4 vv_q_0_0 = (vv_f4){vv_q_0_0_word, vv_q_0_0_word, vv_q_0_0_word, vv_q_0_0_word};
float vv_q_0_1_word;
(memcpy)(&vv_q_0_1_word, a0.data + 4, 4);
const vv_f4 vv_q_0_1 = (vv_f4){vv_q_0_1_word, vv_q_0_1_word, vv_q_0_1_word, vv_q_0_1_word};
do {
vv_f4 vv_m7_1_0_lo, vv_m7_1_0_hi;
(memcpy)(&vv_m7_1_0_lo, a1.data + s7, 16);
(memcpy)(&vv_m7_1_0_hi, a1.data + s7 + 16, 16);
const vv_f4 vv_m7_1_0 = __builtin_shufflevector(vv_m7_1_0_lo, vv_m7_1_0_hi, 0, 2, 4, 6);
const vv_f4 vv_m7_1_1 = __builtin_shufflevector(vv_m7_1_0_lo, vv_m7_1_0_hi, 1, 3, 5, 7);
const vv_f4 vv_c0_1 = vv_q_0_0;
const vv_f4 vv_c0_2 = vv_m7_1_0;
const vv_d4 vv_c0_3 = __builtin_convertvector(vv_c0_1, vv_d4);
const vv_d4 vv_c0_4 = __builtin_convertvector(vv_c0_2, vv_d4);
const vv_d4 vv_c0_5 = vv_c0_3 - vv_c0_4;
const vv_d4 vv_c0_6 = vv_c0_5 * vv_c0_5;
const vv_d4 vv_c0_7 = vv_seed + vv_c0_6;
const vv_f4 vv_c1_1 = vv_q_0_1;
const vv_f4 vv_c1_2 = vv_m7_1_1;
const vv_d4 vv_c1_3 = __builtin_convertvector(vv_c1_1, vv_d4);
const vv_d4 vv_c1_4 = __builtin_convertvector(vv_c1_2, vv_d4);
const vv_d4 vv_c1_5 = vv_c1_3 - vv_c1_4;
const vv_d4 vv_c1_6 = vv_c1_5 * vv_c1_5;
const vv_d4 vv_c1_7 = vv_c0_7 + vv_c1_6;
const vv_f4 vv_result = __builtin_convertvector(vv_c1_7, vv_f4);
vv_u4 vv_bits;
(memcpy)(&vv_bits, &vv_result, 16);
if ((vv_bits[0] & UINT32_C(2147483647)) > UINT64_C(2139095040) || (vv_bits[1] & UINT32_C(2147483647)) > UINT64_C(2139095040) || (vv_bits[2] & UINT32_C(2147483647)) > UINT64_C(2139095040) || (vv_bits[3] & UINT32_C(2147483647)) > UINT64_C(2139095040)) { break; }
(memcpy)(a2.data + s8, &vv_result, 16);
s7 += UINT64_C(32);
s8 += UINT64_C(16);
s5 += UINT64_C(4);
} while ((a4 - s5) > UINT64_C(4));
}
L3_rows_scalar:
#endif
if (s5 < a4) goto L4; goto L26;
L4: s6 = UINT64_C(0); goto L5;
L5: s17 = UINT64_C(0); goto L6;
L6: 
#if defined(__OPTIMIZE__) && !defined(__OPTIMIZE_SIZE__)
if (!(s6 < a3)) goto L20; if (a3 - s6 <= UINT64_C(2)) goto L7_short_6_0; goto L7;
L6_long: if (s6 < a3) goto L7; goto L20;
#else
if (s6 < a3) goto L7; goto L20;
#endif
L7: s9 = s6 << (UINT64_C(2) & 63); goto L8;
L8: {
  const uint64_t offset = s9;
  if (a0.len < 4 || offset > a0.len - 4) goto L27;
#ifdef VV_LITTLE_WORD
    uint32_t in_element;
    (memcpy)(&in_element, a0.data + offset, sizeof in_element);
    uint64_t value = VV_LITTLE_WORD(32, in_element);
#else
    uint64_t value = (uint64_t)(a0.data + offset)[0] | ((uint64_t)(a0.data + offset)[1] << 8) | ((uint64_t)(a0.data + offset)[2] << 16) | ((uint64_t)(a0.data + offset)[3] << 24);
#endif
  s10 = value; goto L9;
}
L9: if (!(s10 <= UINT32_MAX)) goto L27; s11 = s10; goto L10;
L10: {
  const uint64_t offset = s7;
  if (a1.len < 4 || offset > a1.len - 4) goto L27;
#ifdef VV_LITTLE_WORD
    uint32_t in_element;
    (memcpy)(&in_element, a1.data + offset, sizeof in_element);
    uint64_t value = VV_LITTLE_WORD(32, in_element);
#else
    uint64_t value = (uint64_t)(a1.data + offset)[0] | ((uint64_t)(a1.data + offset)[1] << 8) | ((uint64_t)(a1.data + offset)[2] << 16) | ((uint64_t)(a1.data + offset)[3] << 24);
#endif
  s10 = value; goto L11;
}
L11: if (!(s10 <= UINT32_MAX)) goto L27; s12 = s10; goto L12;
L12: s13 = vv_ieee_bits64((double)vv_ieee_f32(s11)); goto L13;
L13: s14 = vv_ieee_bits64((double)vv_ieee_f32(s12)); goto L14;
L14: s15 = vv_ieee_bits64(vv_ieee_f64(s13) - vv_ieee_f64(s14)); goto L15;
L15: s16 = vv_ieee_bits64(vv_ieee_f64(s15) * vv_ieee_f64(s15)); goto L16;
L16: s17 = vv_ieee_bits64(vv_ieee_f64(s17) + vv_ieee_f64(s16)); goto L17;
L17: s7 = s7 + UINT64_C(4); goto L18;
L18: s6 = s6 + UINT64_C(1); goto L19;
L19: 
#if defined(__OPTIMIZE__) && !defined(__OPTIMIZE_SIZE__)
goto L6_long;
#else
goto L6;
#endif
L20: s18 = vv_ieee_bits32((float)vv_ieee_f64(s17)); goto L21;
L21: s10 = s18; goto L22;
L22: {
  const uint64_t offset = s8;
  const uint64_t value = s10;
  if (a2.len < 4 || offset > a2.len - 4 || value > UINT64_C(4294967295)) goto L27;
#ifdef VV_LITTLE_WORD
    uint32_t out_element = VV_LITTLE_WORD(32, (uint32_t)value);
    (memcpy)(a2.data + offset, &out_element, sizeof out_element);
#else
    (a2.data + offset)[0] = (uint8_t)value;
    (a2.data + offset)[1] = (uint8_t)(value >> 8);
    (a2.data + offset)[2] = (uint8_t)(value >> 16);
    (a2.data + offset)[3] = (uint8_t)(value >> 24);
#endif
  goto L23;
}
L23: s8 = s8 + UINT64_C(4); goto L24;
L24: s5 = s5 + UINT64_C(1); goto L25;
L25: 
#if defined(__x86_64__) && defined(__SSE2__) && defined(__OPTIMIZE__) && !defined(__OPTIMIZE_SIZE__) && (defined(__clang__) || __GNUC__ >= 12)
goto L3_rows_scalar;
#else
goto L3;
#endif
L26: return true;
L27: return false;

#if defined(__OPTIMIZE__) && !defined(__OPTIMIZE_SIZE__)
L7_short_6_0: s9 = s6 << (UINT64_C(2) & 63); goto L8_short_6_0;
L8_short_6_0: {
  const uint64_t offset = s9;
  if (a0.len < 4 || offset > a0.len - 4) goto L27;
#ifdef VV_LITTLE_WORD
    uint32_t in_element;
    (memcpy)(&in_element, a0.data + offset, sizeof in_element);
    uint64_t value = VV_LITTLE_WORD(32, in_element);
#else
    uint64_t value = (uint64_t)(a0.data + offset)[0] | ((uint64_t)(a0.data + offset)[1] << 8) | ((uint64_t)(a0.data + offset)[2] << 16) | ((uint64_t)(a0.data + offset)[3] << 24);
#endif
  s10 = value; goto L9_short_6_0;
}
L9_short_6_0: if (!(s10 <= UINT32_MAX)) goto L27; s11 = s10; goto L10_short_6_0;
L10_short_6_0: {
  const uint64_t offset = s7;
  if (a1.len < 4 || offset > a1.len - 4) goto L27;
#ifdef VV_LITTLE_WORD
    uint32_t in_element;
    (memcpy)(&in_element, a1.data + offset, sizeof in_element);
    uint64_t value = VV_LITTLE_WORD(32, in_element);
#else
    uint64_t value = (uint64_t)(a1.data + offset)[0] | ((uint64_t)(a1.data + offset)[1] << 8) | ((uint64_t)(a1.data + offset)[2] << 16) | ((uint64_t)(a1.data + offset)[3] << 24);
#endif
  s10 = value; goto L11_short_6_0;
}
L11_short_6_0: if (!(s10 <= UINT32_MAX)) goto L27; s12 = s10; goto L12_short_6_0;
L12_short_6_0: s13 = vv_ieee_bits64((double)vv_ieee_f32(s11)); goto L13_short_6_0;
L13_short_6_0: s14 = vv_ieee_bits64((double)vv_ieee_f32(s12)); goto L14_short_6_0;
L14_short_6_0: s15 = vv_ieee_bits64(vv_ieee_f64(s13) - vv_ieee_f64(s14)); goto L15_short_6_0;
L15_short_6_0: s16 = vv_ieee_bits64(vv_ieee_f64(s15) * vv_ieee_f64(s15)); goto L16_short_6_0;
L16_short_6_0: s17 = vv_ieee_bits64(vv_ieee_f64(s17) + vv_ieee_f64(s16)); goto L17_short_6_0;
L17_short_6_0: s7 = s7 + UINT64_C(4); goto L18_short_6_0;
L18_short_6_0: s6 = s6 + UINT64_C(1); goto L19_short_6_0;
L19_short_6_0: if (s6 < a3) goto L7_short_6_1; goto L20;
L7_short_6_1: s9 = s6 << (UINT64_C(2) & 63); goto L8_short_6_1;
L8_short_6_1: {
  const uint64_t offset = s9;
  if (a0.len < 4 || offset > a0.len - 4) goto L27;
#ifdef VV_LITTLE_WORD
    uint32_t in_element;
    (memcpy)(&in_element, a0.data + offset, sizeof in_element);
    uint64_t value = VV_LITTLE_WORD(32, in_element);
#else
    uint64_t value = (uint64_t)(a0.data + offset)[0] | ((uint64_t)(a0.data + offset)[1] << 8) | ((uint64_t)(a0.data + offset)[2] << 16) | ((uint64_t)(a0.data + offset)[3] << 24);
#endif
  s10 = value; goto L9_short_6_1;
}
L9_short_6_1: if (!(s10 <= UINT32_MAX)) goto L27; s11 = s10; goto L10_short_6_1;
L10_short_6_1: {
  const uint64_t offset = s7;
  if (a1.len < 4 || offset > a1.len - 4) goto L27;
#ifdef VV_LITTLE_WORD
    uint32_t in_element;
    (memcpy)(&in_element, a1.data + offset, sizeof in_element);
    uint64_t value = VV_LITTLE_WORD(32, in_element);
#else
    uint64_t value = (uint64_t)(a1.data + offset)[0] | ((uint64_t)(a1.data + offset)[1] << 8) | ((uint64_t)(a1.data + offset)[2] << 16) | ((uint64_t)(a1.data + offset)[3] << 24);
#endif
  s10 = value; goto L11_short_6_1;
}
L11_short_6_1: if (!(s10 <= UINT32_MAX)) goto L27; s12 = s10; goto L12_short_6_1;
L12_short_6_1: s13 = vv_ieee_bits64((double)vv_ieee_f32(s11)); goto L13_short_6_1;
L13_short_6_1: s14 = vv_ieee_bits64((double)vv_ieee_f32(s12)); goto L14_short_6_1;
L14_short_6_1: s15 = vv_ieee_bits64(vv_ieee_f64(s13) - vv_ieee_f64(s14)); goto L15_short_6_1;
L15_short_6_1: s16 = vv_ieee_bits64(vv_ieee_f64(s15) * vv_ieee_f64(s15)); goto L16_short_6_1;
L16_short_6_1: s17 = vv_ieee_bits64(vv_ieee_f64(s17) + vv_ieee_f64(s16)); goto L17_short_6_1;
L17_short_6_1: s7 = s7 + UINT64_C(4); goto L18_short_6_1;
L18_short_6_1: s6 = s6 + UINT64_C(1); goto L19_short_6_1;
L19_short_6_1: goto L20;
#endif
}

extern size_t manual_rows(const uint8_t*,const uint8_t*,uint8_t*,size_t,size_t);

bool vive_distances(const uint8_t *p0, size_t n0, const uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint64_t x3, uint64_t x4) {
  if (!vv_ieee_admitted()) return false;
  if (!vv_byte_range_valid(p0, n0)) return false;
  if (vv_byte_ranges_overlap(p0, n0, p2, n2)) return false;
  if (!vv_byte_range_valid(p1, n1)) return false;
  if (vv_byte_ranges_overlap(p1, n1, p2, n2)) return false;
  if (!vv_byte_range_valid(p2, n2)) return false;
  vv_bytes x0 = { p0, n0 };
  vv_bytes x1 = { p1, n1 };
  vv_mutbytes x2 = { p2, n2 };
  if (x3>2 && x3<=n0/4 && x4<=n2/4 && x4<=n1/4/x3) {
    size_t i=manual_rows(p0,p1,p2,x3,x4);
    if (i==x4) return true;
    x1.data+=4*x3*i; x1.len-=4*x3*i; x2.data+=4*i; x2.len-=4*i; x4-=i;
  }
  if (!vv_p_0(x0, x1, x2, x3, x4)) return false;

  return true;
}

