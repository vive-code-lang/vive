#include "values.h"
#include <string.h>



static inline uint64_t vv_ashr32(uint64_t raw, uint64_t amount) {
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

static inline bool vv_p_0(const vv_mutbytes *a0, const vv_bytes *a1, uint64_t *restrict a2, uint64_t *restrict a3, uint64_t *restrict a4, uint64_t *restrict a5, uint64_t *restrict a6, uint64_t *restrict a7, uint64_t *restrict a8);
static inline bool vv_p_1(const vv_mutbytes *a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3);
static inline bool vv_p_2(const vv_mutbytes *a0, uint64_t *restrict a1, uint64_t *restrict a2);
static inline bool vv_p_3(const vv_mutbytes *a0, uint64_t *restrict a1, uint64_t *restrict a2);
static inline bool vv_p_4(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2);
static inline bool vv_p_5(const vv_mutbytes *a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3);
static inline bool vv_p_6(const vv_mutbytes *a0, uint64_t *restrict a1, const vv_bytes *a2);
static inline bool vv_p_7(uint64_t *restrict a0);

static inline bool vv_p_0(const vv_mutbytes *a0, const vv_bytes *a1, uint64_t *restrict a2, uint64_t *restrict a3, uint64_t *restrict a4, uint64_t *restrict a5, uint64_t *restrict a6, uint64_t *restrict a7, uint64_t *restrict a8) {
  uint64_t s9;
  uint64_t s10;
  uint64_t s11;
  uint64_t s12;
  uint64_t s13;
  goto L0;
L0: if ((*a4) == UINT64_C(9223372036854775808)) goto L26; goto L1;
L1: if (UINT64_C(9223372036854775807) < (*a5)) goto L26; goto L2;
L2: s9 = UINT64_C(0); goto L3;
L3: s10 = UINT64_C(1); goto L4;
L4: s12 = (*a3); goto L5;
L5: if (vv_p_1(&(*a0), &s9, &s12, &s10)) goto L6; goto L30;
L6: if (!(s9 < (*a0).len && UINT64_C(10) <= UINT8_MAX)) goto L30; (*a0).data[s9] = (uint8_t)UINT64_C(10); goto L7;
L7: s9 = s9 + UINT64_C(1); goto L8;
L8: if (vv_p_3(&(*a0), &s9, &(*a4))) goto L9; goto L30;
L9: {
  const uint64_t offset = s9;
  const uint64_t value = UINT64_C(539831614);
  if ((*a0).len < 4 || offset > (*a0).len - 4 || value > UINT64_C(4294967295)) goto L30;
#ifdef VV_BIG_WORD
    uint32_t out_element = VV_BIG_WORD(32, (uint32_t)value);
    (memcpy)((*a0).data + offset, &out_element, sizeof out_element);
#else
    ((*a0).data + offset)[0] = (uint8_t)(value >> 24);
    ((*a0).data + offset)[1] = (uint8_t)(value >> 16);
    ((*a0).data + offset)[2] = (uint8_t)(value >> 8);
    ((*a0).data + offset)[3] = (uint8_t)value;
#endif
  goto L10;
}
L10: s9 = s9 + UINT64_C(4); goto L11;
L11: if (!(s9 < (*a0).len && UINT64_C(32) <= UINT8_MAX)) goto L30; (*a0).data[s9] = (uint8_t)UINT64_C(32); goto L12;
L12: s9 = s9 + UINT64_C(1); goto L13;
L13: s11 = (*a4) + (*a5); goto L14;
L14: if (vv_p_3(&(*a0), &s9, &s11)) goto L15; goto L30;
L15: s13 = s9; goto L16;
L16: if ((*a2) == UINT64_C(0)) goto L18; goto L17;
L17: if (vv_p_6(&(*a0), &s9, &(*a1))) goto L18; goto L30;
L18: if (!(s9 < (*a0).len && UINT64_C(10) <= UINT8_MAX)) goto L30; (*a0).data[s9] = (uint8_t)UINT64_C(10); goto L19;
L19: s9 = s9 + UINT64_C(1); goto L20;
L20: {
  const uint64_t offset = s9;
  const uint64_t value = UINT64_C(2570);
  if ((*a0).len < 2 || offset > (*a0).len - 2 || value > UINT64_C(65535)) goto L30;
#ifdef VV_BIG_WORD
    uint16_t out_element = VV_BIG_WORD(16, (uint16_t)value);
    (memcpy)((*a0).data + offset, &out_element, sizeof out_element);
#else
    ((*a0).data + offset)[0] = (uint8_t)(value >> 8);
    ((*a0).data + offset)[1] = (uint8_t)value;
#endif
  goto L21;
}
L21: (*a6) = s13; goto L22;
L22: (*a7) = s9; goto L23;
L23: (*a8) = (*a3) + UINT64_C(1); goto L24;
L24: (*a8) = (*a8) & UINT64_C(4294967295); goto L25;
L25: return true;
L26: (*a6) = UINT64_C(0); goto L27;
L27: (*a7) = UINT64_C(0); goto L28;
L28: (*a8) = (*a3); goto L29;
L29: return true;
L30: return false;
}

static inline bool vv_p_1(const vv_mutbytes *a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3) {
  uint64_t s4;
  uint64_t s5;
  goto L0;
L0: (*a2) = vv_ashr32((*a2), UINT64_C(0)); goto L1;
L1: s4 = (*a2) >> (UINT64_C(63) & 63); goto L2;
L2: s5 = (*a3); goto L3;
L3: if (s4 == UINT64_C(0)) goto L8; goto L4;
L4: if (!((*a1) < (*a0).len && UINT64_C(45) <= UINT8_MAX)) goto L18; (*a0).data[(*a1)] = (uint8_t)UINT64_C(45); goto L5;
L5: (*a1) = (*a1) + UINT64_C(1); goto L6;
L6: (*a2) = UINT64_C(0) - (*a2); goto L7;
L7: s5 = s5 - UINT64_C(1); goto L8;
L8: if (UINT64_C(3) <= s5) goto L9; goto L12;
L9: if ((*a2) < UINT64_C(100)) goto L10; goto L12;
L10: if (!((*a1) < (*a0).len && UINT64_C(48) <= UINT8_MAX)) goto L18; (*a0).data[(*a1)] = (uint8_t)UINT64_C(48); goto L11;
L11: (*a1) = (*a1) + UINT64_C(1); goto L12;
L12: if (UINT64_C(2) <= s5) goto L13; goto L16;
L13: if ((*a2) < UINT64_C(10)) goto L14; goto L16;
L14: if (!((*a1) < (*a0).len && UINT64_C(48) <= UINT8_MAX)) goto L18; (*a0).data[(*a1)] = (uint8_t)UINT64_C(48); goto L15;
L15: (*a1) = (*a1) + UINT64_C(1); goto L16;
L16: if (vv_p_2(&(*a0), &(*a1), &(*a2))) goto L17; goto L18;
L17: return true;
L18: return false;
}

static inline bool vv_p_2(const vv_mutbytes *a0, uint64_t *restrict a1, uint64_t *restrict a2) {
  uint64_t s3;
  uint64_t s4;
  uint64_t s5;
  uint64_t s6;
  goto L0;
L0: s3 = (*a2); goto L1;
L1: s5 = (*a1); goto L2;
L2: (*a1) = (*a1) + UINT64_C(1); goto L3;
L3: { const uint64_t n = s3, d = UINT64_C(10); if (!(d != 0)) goto L13; s3 = n / d; s4 = n % d; goto L4; }
L4: if (s3 == UINT64_C(0)) goto L5; goto L2;
L5: s6 = (*a1); goto L6;
L6: s3 = (*a2); goto L7;
L7: { const uint64_t n = s3, d = UINT64_C(10); if (!(d != 0)) goto L13; s3 = n / d; s4 = n % d; goto L8; }
L8: s4 = s4 + UINT64_C(48); goto L9;
L9: s6 = s6 - UINT64_C(1); goto L10;
L10: if (!(s6 < (*a0).len && s4 <= UINT8_MAX)) goto L13; (*a0).data[s6] = (uint8_t)s4; goto L11;
L11: if (s5 < s6) goto L7; goto L12;
L12: return true;
L13: return false;
}

static inline bool vv_p_3(const vv_mutbytes *a0, uint64_t *restrict a1, uint64_t *restrict a2) {
  uint64_t s3;
  uint64_t s4;
  uint64_t s5;
  uint64_t s6;
  goto L0;
L0: s3 = (*a2); goto L1;
L1: s4 = UINT64_C(0); goto L2;
L2: s5 = UINT64_C(3600000); goto L3;
L3: if (vv_p_4(&s3, &s5, &s4)) goto L4; goto L21;
L4: s6 = UINT64_C(2); goto L5;
L5: if (vv_p_1(&(*a0), &(*a1), &s3, &s6)) goto L6; goto L21;
L6: if (!((*a1) < (*a0).len && UINT64_C(58) <= UINT8_MAX)) goto L21; (*a0).data[(*a1)] = (uint8_t)UINT64_C(58); goto L7;
L7: (*a1) = (*a1) + UINT64_C(1); goto L8;
L8: s5 = UINT64_C(60000); goto L9;
L9: if (vv_p_5(&(*a0), &(*a1), &(*a2), &s5)) goto L10; goto L21;
L10: if (!((*a1) < (*a0).len && UINT64_C(58) <= UINT8_MAX)) goto L21; (*a0).data[(*a1)] = (uint8_t)UINT64_C(58); goto L11;
L11: (*a1) = (*a1) + UINT64_C(1); goto L12;
L12: s5 = UINT64_C(1000); goto L13;
L13: if (vv_p_5(&(*a0), &(*a1), &(*a2), &s5)) goto L14; goto L21;
L14: if (!((*a1) < (*a0).len && UINT64_C(44) <= UINT8_MAX)) goto L21; (*a0).data[(*a1)] = (uint8_t)UINT64_C(44); goto L15;
L15: (*a1) = (*a1) + UINT64_C(1); goto L16;
L16: s3 = (*a2); goto L17;
L17: if (vv_p_4(&s3, &s5, &s4)) goto L18; goto L21;
L18: s6 = UINT64_C(3); goto L19;
L19: if (vv_p_1(&(*a0), &(*a1), &s4, &s6)) goto L20; goto L21;
L20: return true;
L21: return false;
}

static inline bool vv_p_4(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2) {
  uint64_t s3;
  goto L0;
L0: s3 = (*a0) >> (UINT64_C(63) & 63); goto L1;
L1: if (s3 == UINT64_C(0)) goto L3; goto L2;
L2: (*a0) = UINT64_C(0) - (*a0); goto L3;
L3: { const uint64_t n = (*a0), d = (*a1); if (!(d != 0)) goto L8; (*a0) = n / d; (*a2) = n % d; goto L4; }
L4: if (s3 == UINT64_C(0)) goto L7; goto L5;
L5: (*a0) = UINT64_C(0) - (*a0); goto L6;
L6: (*a2) = UINT64_C(0) - (*a2); goto L7;
L7: return true;
L8: return false;
}

static inline bool vv_p_5(const vv_mutbytes *a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3) {
  uint64_t s4;
  uint64_t s5;
  uint64_t s6;
  uint64_t s7;
  goto L0;
L0: s7 = (*a2); goto L1;
L1: s4 = UINT64_C(0); goto L2;
L2: if (vv_p_4(&s7, &(*a3), &s4)) goto L3; goto L9;
L3: s7 = vv_ashr32(s7, UINT64_C(0)); goto L4;
L4: s5 = UINT64_C(60); goto L5;
L5: if (vv_p_4(&s7, &s5, &s4)) goto L6; goto L9;
L6: s6 = UINT64_C(2); goto L7;
L7: if (vv_p_1(&(*a0), &(*a1), &s4, &s6)) goto L8; goto L9;
L8: return true;
L9: return false;
}

static inline bool vv_p_6(const vv_mutbytes *a0, uint64_t *restrict a1, const vv_bytes *a2) {
  uint64_t s3;
  uint64_t s4;
  uint64_t s5;
  uint64_t s6;
  uint64_t s7;
  uint64_t s8;
  uint64_t s9;
  uint64_t s10;
  goto L0;
L0: s3 = (*a2).len; goto L1;
L1: if (!((*a1) < (*a0).len && UINT64_C(32) <= UINT8_MAX)) goto L22; (*a0).data[(*a1)] = (uint8_t)UINT64_C(32); goto L2;
L2: (*a1) = (*a1) + UINT64_C(1); goto L3;
L3: s4 = UINT64_C(0); goto L4;
L4: s10 = UINT64_C(3); goto L5;
L5: s6 = s4; goto L6;
L6: if (vv_p_7(&s6)) goto L7; goto L21;
L7: {
  const uint64_t offset = (*a1);
  const uint64_t value = s6;
  if ((*a0).len < 4 || offset > (*a0).len - 4 || value > UINT64_C(4294967295)) goto L22;
#ifdef VV_BIG_WORD
    uint32_t out_element = VV_BIG_WORD(32, (uint32_t)value);
    (memcpy)((*a0).data + offset, &out_element, sizeof out_element);
#else
    ((*a0).data + offset)[0] = (uint8_t)(value >> 24);
    ((*a0).data + offset)[1] = (uint8_t)(value >> 16);
    ((*a0).data + offset)[2] = (uint8_t)(value >> 8);
    ((*a0).data + offset)[3] = (uint8_t)value;
#endif
  goto L8;
}
L8: (*a1) = (*a1) + UINT64_C(4); goto L9;
L9: if (s3 == UINT64_C(16)) goto L10; goto L17;
L10: s7 = s4 & UINT64_C(1); goto L11;
L11: s7 = s7 << (UINT64_C(3) & 63); goto L12;
L12: s8 = s4 >> (UINT64_C(1) & 63); goto L13;
L13: s8 = s8 << (UINT64_C(2) & 63); goto L14;
L14: s5 = s7 + s8; goto L15;
L15: {
  const uint64_t offset = s5;
  if ((*a2).len < 4 || offset > (*a2).len - 4) goto L22;
#ifdef VV_LITTLE_WORD
    uint32_t in_element;
    (memcpy)(&in_element, (*a2).data + offset, sizeof in_element);
    uint64_t value = VV_LITTLE_WORD(32, in_element);
#else
    uint64_t value = (uint64_t)((*a2).data + offset)[0] | ((uint64_t)((*a2).data + offset)[1] << 8) | ((uint64_t)((*a2).data + offset)[2] << 16) | ((uint64_t)((*a2).data + offset)[3] << 24);
#endif
  s9 = value; goto L16;
}
L16: goto L18;
L17: s9 = UINT64_C(4294967295); goto L18;
L18: if (vv_p_1(&(*a0), &(*a1), &s9, &s10)) goto L19; goto L22;
L19: s4 = s4 + UINT64_C(1); goto L20;
L20: goto L5;
L21: return true;
L22: return false;
}

static inline bool vv_p_7(uint64_t *restrict a0) {
  goto L0;
L0: {
  static const uint32_t table[] = {
    542650682,542650938,542716218,542716474
  };
  if (!((*a0) < UINT64_C(4))) goto L2; (*a0) = table[(*a0)]; goto L1;
}
L1: return true;
L2: return false;
}

bool vive_srt_packet(uint8_t *p0, size_t n0, const uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t *result0, uint64_t *result1, uint64_t *result2) {
  if (!vv_byte_range_valid(result0, sizeof *result0)) return false;
  if (vv_byte_ranges_overlap(result0, sizeof *result0, result1, sizeof *result1)) return false;
  if (vv_byte_ranges_overlap(result0, sizeof *result0, result2, sizeof *result2)) return false;
  if (!vv_byte_range_valid(result1, sizeof *result1)) return false;
  if (vv_byte_ranges_overlap(result1, sizeof *result1, result2, sizeof *result2)) return false;
  if (!vv_byte_range_valid(result2, sizeof *result2)) return false;
  if (!vv_byte_range_valid(p0, n0) || vv_byte_ranges_overlap(p0, n0, result0, sizeof *result0) || vv_byte_ranges_overlap(p0, n0, result1, sizeof *result1) || vv_byte_ranges_overlap(p0, n0, result2, sizeof *result2)) return false;
  if (vv_byte_ranges_overlap(p0, n0, p1, n1)) return false;
  if (!vv_byte_range_valid(p1, n1) || vv_byte_ranges_overlap(p1, n1, result0, sizeof *result0) || vv_byte_ranges_overlap(p1, n1, result1, sizeof *result1) || vv_byte_ranges_overlap(p1, n1, result2, sizeof *result2)) return false;
  vv_mutbytes x0 = { p0, n0 };
  vv_bytes x1 = { p1, n1 };
  uint64_t x6;
  uint64_t x7;
  uint64_t x8;
  if (!vv_p_0(&x0, &x1, &x2, &x3, &x4, &x5, &x6, &x7, &x8)) return false;
  *result0 = x6;
  *result1 = x7;
  *result2 = x8;
  return true;
}

