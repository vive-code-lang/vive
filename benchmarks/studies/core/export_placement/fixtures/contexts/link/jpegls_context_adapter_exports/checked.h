#include "values.h"
#include <string.h>


static inline uint64_t vv_local_18_vive_jls_downscale_ashr32(uint64_t raw, uint64_t amount) {
  const unsigned k = (unsigned)(amount & 31);
  const uint32_t bits = (uint32_t)raw;
#if !defined(VV_SIGNED_PORTABLE) && (defined(__clang__) || defined(__GNUC__)) && ((-2 >> 1) == -1)
  int32_t value;
  (memcpy)(&value, &bits, sizeof value);
  return (uint64_t)(int64_t)(value >> k);
#else
  const uint64_t sign = UINT64_C(2147483648);
  return (((uint64_t)bits ^ sign) >> k) - (sign >> k);
#endif
}

static inline bool vv_local_18_vive_jls_downscale_p_0(const vv_mutbytes a0, const vv_mutbytes a1, const vv_mutbytes a2, uint64_t *restrict a3, uint64_t *restrict a4, uint64_t *restrict a5);
static inline bool vv_local_18_vive_jls_downscale_p_1(const vv_mutbytes a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3);
static inline bool vv_local_18_vive_jls_downscale_p_2(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3);
static inline bool vv_local_18_vive_jls_downscale_p_3(const vv_mutbytes a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3);

static inline bool vv_local_18_vive_jls_downscale_p_0(const vv_mutbytes a0, const vv_mutbytes a1, const vv_mutbytes a2, uint64_t *restrict a3, uint64_t *restrict a4, uint64_t *restrict a5) {
  uint64_t s6;
  uint64_t s7;
  uint64_t s8;
  uint64_t s9;
  goto L0;
L0: if ((*a3) < UINT64_C(367)) goto L1; goto L10;
L1: s6 = (*a3) << (UINT64_C(2) & 63); goto L2;
L2: if (vv_local_18_vive_jls_downscale_p_1(a0, &s6, &(*a5), &s7)) goto L3; goto L10;
L3: if (vv_local_18_vive_jls_downscale_p_1(a1, &s6, &(*a5), &s8)) goto L4; goto L10;
L4: if (vv_local_18_vive_jls_downscale_p_1(a2, &s6, &(*a5), &s9)) goto L5; goto L10;
L5: if (vv_local_18_vive_jls_downscale_p_2(&s7, &s8, &s9, &(*a4))) goto L6; goto L10;
L6: if (vv_local_18_vive_jls_downscale_p_3(a0, &s6, &(*a5), &s7)) goto L7; goto L10;
L7: if (vv_local_18_vive_jls_downscale_p_3(a1, &s6, &(*a5), &s8)) goto L8; goto L10;
L8: if (vv_local_18_vive_jls_downscale_p_3(a2, &s6, &(*a5), &s9)) goto L9; goto L10;
L9: return true;
L10: return false;
}

static inline bool vv_local_18_vive_jls_downscale_p_1(const vv_mutbytes a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3) {
  uint64_t s4;
  goto L0;
L0: if ((*a2) == UINT64_C(0)) goto L1; goto L3;
L1: {
  const uint64_t offset = (*a1);
  if (a0.len < 4 || offset > a0.len - 4) goto L6;
#ifdef VV_LITTLE_WORD
    uint32_t in_element;
    (memcpy)(&in_element, a0.data + offset, sizeof in_element);
    uint64_t value = VV_LITTLE_WORD(32, in_element);
#else
    uint64_t value = (uint64_t)(a0.data + offset)[0] | ((uint64_t)(a0.data + offset)[1] << 8) | ((uint64_t)(a0.data + offset)[2] << 16) | ((uint64_t)(a0.data + offset)[3] << 24);
#endif
  s4 = value; goto L2;
}
L2: goto L4;
L3: {
  const uint64_t offset = (*a1);
  if (a0.len < 4 || offset > a0.len - 4) goto L6;
#ifdef VV_BIG_WORD
    uint32_t in_element;
    (memcpy)(&in_element, a0.data + offset, sizeof in_element);
    uint64_t value = VV_BIG_WORD(32, in_element);
#else
    uint64_t value = ((uint64_t)(a0.data + offset)[0] << 24) | ((uint64_t)(a0.data + offset)[1] << 16) | ((uint64_t)(a0.data + offset)[2] << 8) | (uint64_t)(a0.data + offset)[3];
#endif
  s4 = value; goto L4;
}
L4: (*a3) = vv_local_18_vive_jls_downscale_ashr32(s4, UINT64_C(0)); goto L5;
L5: return true;
L6: return false;
}

static inline bool vv_local_18_vive_jls_downscale_p_2(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3) {
  goto L0;
L0: if ((*a2) == (*a3)) goto L1; goto L4;
L1: (*a0) = vv_local_18_vive_jls_downscale_ashr32((*a0), UINT64_C(1)); goto L2;
L2: (*a1) = vv_local_18_vive_jls_downscale_ashr32((*a1), UINT64_C(1)); goto L3;
L3: (*a2) = vv_local_18_vive_jls_downscale_ashr32((*a2), UINT64_C(1)); goto L4;
L4: if ((*a2) < UINT64_C(2147483647)) goto L5; goto L7;
L5: (*a2) = (*a2) + UINT64_C(1); goto L6;
L6: return true;
L7: return false;
}

static inline bool vv_local_18_vive_jls_downscale_p_3(const vv_mutbytes a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3) {
  uint64_t s4;
  goto L0;
L0: s4 = (*a3) & UINT64_C(4294967295); goto L1;
L1: if ((*a2) == UINT64_C(0)) goto L2; goto L4;
L2: {
  const uint64_t offset = (*a1);
  const uint64_t value = s4;
  if (a0.len < 4 || offset > a0.len - 4 || value > UINT64_C(4294967295)) goto L6;
#ifdef VV_LITTLE_WORD
    uint32_t out_element = VV_LITTLE_WORD(32, (uint32_t)value);
    (memcpy)(a0.data + offset, &out_element, sizeof out_element);
#else
    (a0.data + offset)[0] = (uint8_t)value;
    (a0.data + offset)[1] = (uint8_t)(value >> 8);
    (a0.data + offset)[2] = (uint8_t)(value >> 16);
    (a0.data + offset)[3] = (uint8_t)(value >> 24);
#endif
  goto L3;
}
L3: return true;
L4: {
  const uint64_t offset = (*a1);
  const uint64_t value = s4;
  if (a0.len < 4 || offset > a0.len - 4 || value > UINT64_C(4294967295)) goto L6;
#ifdef VV_BIG_WORD
    uint32_t out_element = VV_BIG_WORD(32, (uint32_t)value);
    (memcpy)(a0.data + offset, &out_element, sizeof out_element);
#else
    (a0.data + offset)[0] = (uint8_t)(value >> 24);
    (a0.data + offset)[1] = (uint8_t)(value >> 16);
    (a0.data + offset)[2] = (uint8_t)(value >> 8);
    (a0.data + offset)[3] = (uint8_t)value;
#endif
  goto L5;
}
L5: return true;
L6: return false;
}

static inline bool vive_jls_downscale(uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint64_t x3, uint64_t x4, uint64_t x5) {
  if (!vv_byte_range_valid(p0, n0)) return false;
  if (vv_byte_ranges_overlap(p0, n0, p1, n1)) return false;
  if (vv_byte_ranges_overlap(p0, n0, p2, n2)) return false;
  if (!vv_byte_range_valid(p1, n1)) return false;
  if (vv_byte_ranges_overlap(p1, n1, p2, n2)) return false;
  if (!vv_byte_range_valid(p2, n2)) return false;
  vv_mutbytes x0 = { p0, n0 };
  vv_mutbytes x1 = { p1, n1 };
  vv_mutbytes x2 = { p2, n2 };
  if (!vv_local_18_vive_jls_downscale_p_0(x0, x1, x2, &x3, &x4, &x5)) return false;

  return true;
}



static inline uint64_t vv_local_16_vive_jls_regular_ashr32(uint64_t raw, uint64_t amount) {
  const unsigned k = (unsigned)(amount & 31);
  const uint32_t bits = (uint32_t)raw;
#if !defined(VV_SIGNED_PORTABLE) && (defined(__clang__) || defined(__GNUC__)) && ((-2 >> 1) == -1)
  int32_t value;
  (memcpy)(&value, &bits, sizeof value);
  return (uint64_t)(int64_t)(value >> k);
#else
  const uint64_t sign = UINT64_C(2147483648);
  return (((uint64_t)bits ^ sign) >> k) - (sign >> k);
#endif
}

static inline bool vv_local_16_vive_jls_regular_p_0(const vv_mutbytes a0, const vv_mutbytes a1, const vv_mutbytes a2, const vv_mutbytes a3, uint64_t *restrict a4, uint64_t *restrict a5, uint64_t *restrict a6, uint64_t *restrict a7, uint64_t *restrict a8, uint64_t *restrict a9);
static inline bool vv_local_16_vive_jls_regular_p_1(const vv_mutbytes a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3);
static inline bool vv_local_16_vive_jls_regular_p_2(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3);
static inline bool vv_local_16_vive_jls_regular_p_3(const vv_mutbytes a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3);

static inline bool vv_local_16_vive_jls_regular_p_0(const vv_mutbytes a0, const vv_mutbytes a1, const vv_mutbytes a2, const vv_mutbytes a3, uint64_t *restrict a4, uint64_t *restrict a5, uint64_t *restrict a6, uint64_t *restrict a7, uint64_t *restrict a8, uint64_t *restrict a9) {
  uint64_t s10;
  uint64_t s11;
  uint64_t s12;
  uint64_t s13;
  uint64_t s14;
  uint64_t s15;
  uint64_t s16;
  uint64_t s17;
  uint64_t s18;
  uint64_t s19;
  goto L0;
L0: if ((*a4) < UINT64_C(365)) goto L1; goto L48;
L1: s10 = (*a4) << (UINT64_C(2) & 63); goto L2;
L2: if (vv_local_16_vive_jls_regular_p_1(a0, &s10, &(*a8), &s11)) goto L3; goto L48;
L3: if (vv_local_16_vive_jls_regular_p_1(a1, &s10, &(*a8), &s12)) goto L4; goto L48;
L4: if (vv_local_16_vive_jls_regular_p_1(a2, &s10, &(*a8), &s13)) goto L5; goto L48;
L5: if (vv_local_16_vive_jls_regular_p_1(a3, &s10, &(*a8), &s14)) goto L6; goto L48;
L6: s16 = vv_local_16_vive_jls_regular_ashr32((*a7), UINT64_C(0)); goto L7;
L7: if (s16 < UINT64_C(9223372036854775808)) goto L10; goto L8;
L8: s15 = UINT64_C(0) - s16; goto L9;
L9: goto L11;
L10: s15 = s16; goto L11;
L11: if (s15 <= UINT64_C(65535)) goto L12; goto L48;
L12: if (s11 <= UINT64_C(2147483647)) goto L13; goto L48;
L13: s11 = s11 + s15; goto L14;
L14: if (s11 <= UINT64_C(2147483647)) goto L15; goto L48;
L15: s16 = s16 * (*a6); goto L16;
L16: s17 = vv_local_16_vive_jls_regular_ashr32(s16, UINT64_C(0)); goto L17;
L17: if (s16 == s17) goto L18; goto L48;
L18: s12 = s12 + s16; goto L19;
L19: s17 = vv_local_16_vive_jls_regular_ashr32(s12, UINT64_C(0)); goto L20;
L20: if (s12 == s17) goto L21; goto L48;
L21: if (vv_local_16_vive_jls_regular_p_2(&s11, &s12, &s14, &(*a5))) goto L22; goto L48;
L22: if (s12 < UINT64_C(9223372036854775808)) goto L34; goto L23;
L23: s18 = UINT64_C(0) - s12; goto L24;
L24: if (s14 <= s18) goto L25; goto L42;
L25: s18 = s18 - s14; goto L26;
L26: if (s18 < s14) goto L27; goto L29;
L27: s12 = UINT64_C(0) - s18; goto L28;
L28: goto L30;
L29: s12 = UINT64_C(1) - s14; goto L30;
L30: s19 = s13 ^ UINT64_C(9223372036854775808); goto L31;
L31: if (UINT64_C(9223372036854775680) < s19) goto L32; goto L42;
L32: s13 = s13 - UINT64_C(1); goto L33;
L33: goto L42;
L34: if (s12 == UINT64_C(0)) goto L42; goto L35;
L35: if (s12 <= s14) goto L36; goto L38;
L36: s12 = s12 - s14; goto L37;
L37: goto L39;
L38: s12 = UINT64_C(0); goto L39;
L39: s19 = s13 ^ UINT64_C(9223372036854775808); goto L40;
L40: if (s19 < UINT64_C(9223372036854775935)) goto L41; goto L42;
L41: s13 = s13 + UINT64_C(1); goto L42;
L42: if (vv_local_16_vive_jls_regular_p_3(a0, &s10, &(*a8), &s11)) goto L43; goto L48;
L43: if (vv_local_16_vive_jls_regular_p_3(a1, &s10, &(*a8), &s12)) goto L44; goto L48;
L44: if (vv_local_16_vive_jls_regular_p_3(a2, &s10, &(*a8), &s13)) goto L45; goto L48;
L45: if (vv_local_16_vive_jls_regular_p_3(a3, &s10, &(*a8), &s14)) goto L46; goto L48;
L46: (*a9) = s16; goto L47;
L47: return true;
L48: return false;
}

static inline bool vv_local_16_vive_jls_regular_p_1(const vv_mutbytes a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3) {
  uint64_t s4;
  goto L0;
L0: if ((*a2) == UINT64_C(0)) goto L1; goto L3;
L1: {
  const uint64_t offset = (*a1);
  if (a0.len < 4 || offset > a0.len - 4) goto L6;
#ifdef VV_LITTLE_WORD
    uint32_t in_element;
    (memcpy)(&in_element, a0.data + offset, sizeof in_element);
    uint64_t value = VV_LITTLE_WORD(32, in_element);
#else
    uint64_t value = (uint64_t)(a0.data + offset)[0] | ((uint64_t)(a0.data + offset)[1] << 8) | ((uint64_t)(a0.data + offset)[2] << 16) | ((uint64_t)(a0.data + offset)[3] << 24);
#endif
  s4 = value; goto L2;
}
L2: goto L4;
L3: {
  const uint64_t offset = (*a1);
  if (a0.len < 4 || offset > a0.len - 4) goto L6;
#ifdef VV_BIG_WORD
    uint32_t in_element;
    (memcpy)(&in_element, a0.data + offset, sizeof in_element);
    uint64_t value = VV_BIG_WORD(32, in_element);
#else
    uint64_t value = ((uint64_t)(a0.data + offset)[0] << 24) | ((uint64_t)(a0.data + offset)[1] << 16) | ((uint64_t)(a0.data + offset)[2] << 8) | (uint64_t)(a0.data + offset)[3];
#endif
  s4 = value; goto L4;
}
L4: (*a3) = vv_local_16_vive_jls_regular_ashr32(s4, UINT64_C(0)); goto L5;
L5: return true;
L6: return false;
}

static inline bool vv_local_16_vive_jls_regular_p_2(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3) {
  goto L0;
L0: if ((*a2) == (*a3)) goto L1; goto L4;
L1: (*a0) = vv_local_16_vive_jls_regular_ashr32((*a0), UINT64_C(1)); goto L2;
L2: (*a1) = vv_local_16_vive_jls_regular_ashr32((*a1), UINT64_C(1)); goto L3;
L3: (*a2) = vv_local_16_vive_jls_regular_ashr32((*a2), UINT64_C(1)); goto L4;
L4: if ((*a2) < UINT64_C(2147483647)) goto L5; goto L7;
L5: (*a2) = (*a2) + UINT64_C(1); goto L6;
L6: return true;
L7: return false;
}

static inline bool vv_local_16_vive_jls_regular_p_3(const vv_mutbytes a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3) {
  uint64_t s4;
  goto L0;
L0: s4 = (*a3) & UINT64_C(4294967295); goto L1;
L1: if ((*a2) == UINT64_C(0)) goto L2; goto L4;
L2: {
  const uint64_t offset = (*a1);
  const uint64_t value = s4;
  if (a0.len < 4 || offset > a0.len - 4 || value > UINT64_C(4294967295)) goto L6;
#ifdef VV_LITTLE_WORD
    uint32_t out_element = VV_LITTLE_WORD(32, (uint32_t)value);
    (memcpy)(a0.data + offset, &out_element, sizeof out_element);
#else
    (a0.data + offset)[0] = (uint8_t)value;
    (a0.data + offset)[1] = (uint8_t)(value >> 8);
    (a0.data + offset)[2] = (uint8_t)(value >> 16);
    (a0.data + offset)[3] = (uint8_t)(value >> 24);
#endif
  goto L3;
}
L3: return true;
L4: {
  const uint64_t offset = (*a1);
  const uint64_t value = s4;
  if (a0.len < 4 || offset > a0.len - 4 || value > UINT64_C(4294967295)) goto L6;
#ifdef VV_BIG_WORD
    uint32_t out_element = VV_BIG_WORD(32, (uint32_t)value);
    (memcpy)(a0.data + offset, &out_element, sizeof out_element);
#else
    (a0.data + offset)[0] = (uint8_t)(value >> 24);
    (a0.data + offset)[1] = (uint8_t)(value >> 16);
    (a0.data + offset)[2] = (uint8_t)(value >> 8);
    (a0.data + offset)[3] = (uint8_t)value;
#endif
  goto L5;
}
L5: return true;
L6: return false;
}

static inline bool vive_jls_regular(uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint8_t *p3, size_t n3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t *result) {
  if (!vv_byte_range_valid(result, sizeof *result)) return false;
  if (!vv_byte_range_valid(p0, n0) || vv_byte_ranges_overlap(p0, n0, result, sizeof *result)) return false;
  if (vv_byte_ranges_overlap(p0, n0, p1, n1)) return false;
  if (vv_byte_ranges_overlap(p0, n0, p2, n2)) return false;
  if (vv_byte_ranges_overlap(p0, n0, p3, n3)) return false;
  if (!vv_byte_range_valid(p1, n1) || vv_byte_ranges_overlap(p1, n1, result, sizeof *result)) return false;
  if (vv_byte_ranges_overlap(p1, n1, p2, n2)) return false;
  if (vv_byte_ranges_overlap(p1, n1, p3, n3)) return false;
  if (!vv_byte_range_valid(p2, n2) || vv_byte_ranges_overlap(p2, n2, result, sizeof *result)) return false;
  if (vv_byte_ranges_overlap(p2, n2, p3, n3)) return false;
  if (!vv_byte_range_valid(p3, n3) || vv_byte_ranges_overlap(p3, n3, result, sizeof *result)) return false;
  vv_mutbytes x0 = { p0, n0 };
  vv_mutbytes x1 = { p1, n1 };
  vv_mutbytes x2 = { p2, n2 };
  vv_mutbytes x3 = { p3, n3 };
  uint64_t x9;
  if (!vv_local_16_vive_jls_regular_p_0(x0, x1, x2, x3, &x4, &x5, &x6, &x7, &x8, &x9)) return false;
  *result = x9;
  return true;
}
