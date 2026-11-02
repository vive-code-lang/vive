#include "values.h"
#include <string.h>


static inline bool vv_local_17_vive_jls_golomb_k_p_0(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3);

static inline bool vv_local_17_vive_jls_golomb_k_p_0(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3) {
  uint64_t s4;
  uint64_t s5;
  uint64_t s6;
  uint64_t s7;
  uint64_t s8;
  goto L0;
L0: if (UINT64_C(0) < (*a0)) goto L1; goto L19;
L1: if ((*a0) <= UINT64_C(2147483647)) goto L2; goto L19;
L2: if ((*a1) <= UINT64_C(2147483647)) goto L3; goto L19;
L3: if ((*a2) <= UINT64_C(1)) goto L4; goto L19;
L4: s4 = (*a1); goto L5;
L5: if ((*a2) == UINT64_C(0)) goto L9; goto L6;
L6: s5 = (*a0) >> (UINT64_C(1) & 63); goto L7;
L7: s4 = s4 + s5; goto L8;
L8: if (s4 <= UINT64_C(2147483647)) goto L9; goto L19;
L9: if (s4 <= (*a0)) goto L10; goto L12;
L10: (*a3) = UINT64_C(0); goto L11;
L11: return true;
L12: s6 = vv_clz64((*a0)); goto L13;
L13: s7 = vv_clz64(s4); goto L14;
L14: (*a3) = s6 - s7; goto L15;
L15: s8 = (*a0) << ((*a3) & 63); goto L16;
L16: if (s8 < s4) goto L17; goto L18;
L17: (*a3) = (*a3) + UINT64_C(1); goto L18;
L18: return true;
L19: return false;
}

static inline bool vive_jls_golomb_k(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result) {
  uint64_t x3;
  if (!vv_local_17_vive_jls_golomb_k_p_0(&x0, &x1, &x2, &x3)) return false;
  *result = x3;
  return true;
}



static inline uint64_t vv_local_23_vive_jls_regular_decode_ashr32(uint64_t raw, uint64_t amount) {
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

static inline uint64_t vv_local_23_vive_jls_regular_decode_ashr64(uint64_t raw, uint64_t amount) {
  const unsigned k = (unsigned)(amount & 63);
  const uint64_t bits = (uint64_t)raw;
#if !defined(VV_SIGNED_PORTABLE) && (defined(__clang__) || defined(__GNUC__)) && ((-2 >> 1) == -1)
  int64_t value;
  (memcpy)(&value, &bits, sizeof value);
  return (uint64_t)(int64_t)(value >> k);
#else
  const uint64_t sign = UINT64_C(9223372036854775808);
  return (((uint64_t)bits ^ sign) >> k) - (sign >> k);
#endif
}

static inline bool vv_local_23_vive_jls_regular_decode_p_0(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3, uint64_t *restrict a4, uint64_t *restrict a5);
static inline bool vv_local_23_vive_jls_regular_decode_p_1(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3, uint64_t *restrict a4);

static inline bool vv_local_23_vive_jls_regular_decode_p_0(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3, uint64_t *restrict a4, uint64_t *restrict a5) {
  uint64_t s6;
  uint64_t s7;
  goto L0;
L0: if (vv_local_23_vive_jls_regular_decode_p_1(&(*a1), &(*a2), &(*a3), &(*a4), &s7)) goto L1; goto L14;
L1: (*a5) = vv_local_23_vive_jls_regular_decode_ashr32((*a0), UINT64_C(0)); goto L2;
L2: s6 = (*a5) & UINT64_C(1); goto L3;
L3: if (s6 == UINT64_C(0)) goto L8; goto L4;
L4: (*a5) = (*a5) + UINT64_C(1); goto L5;
L5: (*a5) = vv_local_23_vive_jls_regular_decode_ashr64((*a5), UINT64_C(1)); goto L6;
L6: (*a5) = UINT64_C(0) - (*a5); goto L7;
L7: goto L9;
L8: (*a5) = vv_local_23_vive_jls_regular_decode_ashr32((*a5), UINT64_C(1)); goto L9;
L9: if (s7 == UINT64_C(0)) goto L10; goto L11;
L10: return true;
L11: (*a5) = (*a5) + UINT64_C(1); goto L12;
L12: (*a5) = UINT64_C(0) - (*a5); goto L13;
L13: return true;
L14: return false;
}

static inline bool vv_local_23_vive_jls_regular_decode_p_1(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3, uint64_t *restrict a4) {
  uint64_t s5;
  uint64_t s6;
  goto L0;
L0: (*a4) = UINT64_C(0); goto L1;
L1: if ((*a2) == UINT64_C(0)) goto L2; goto L9;
L2: if ((*a3) == UINT64_C(0)) goto L3; goto L9;
L3: s5 = vv_local_23_vive_jls_regular_decode_ashr32((*a1), UINT64_C(0)); goto L4;
L4: if (s5 < UINT64_C(9223372036854775808)) goto L9; goto L5;
L5: s6 = UINT64_C(0) - s5; goto L6;
L6: s6 = s6 << (UINT64_C(1) & 63); goto L7;
L7: if ((*a0) <= s6) goto L8; goto L9;
L8: (*a4) = UINT64_C(1); goto L9;
L9: return true;
}

static inline bool vive_jls_regular_decode(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t *result) {
  uint64_t x5;
  if (!vv_local_23_vive_jls_regular_decode_p_0(&x0, &x1, &x2, &x3, &x4, &x5)) return false;
  *result = x5;
  return true;
}



static inline uint64_t vv_local_23_vive_jls_regular_encode_ashr32(uint64_t raw, uint64_t amount) {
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

static inline bool vv_local_23_vive_jls_regular_encode_p_0(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3, uint64_t *restrict a4, uint64_t *restrict a5, uint64_t *restrict a6, uint64_t *restrict a7);
static inline bool vv_local_23_vive_jls_regular_encode_p_1(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3, uint64_t *restrict a4);

static inline bool vv_local_23_vive_jls_regular_encode_p_0(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3, uint64_t *restrict a4, uint64_t *restrict a5, uint64_t *restrict a6, uint64_t *restrict a7) {
  uint64_t s8;
  uint64_t s9;
  uint64_t s10;
  uint64_t s11;
  goto L0;
L0: if (UINT64_C(0) < (*a1)) goto L1; goto L20;
L1: if ((*a1) <= UINT64_C(65536)) goto L2; goto L20;
L2: s8 = vv_local_23_vive_jls_regular_encode_ashr32((*a0), UINT64_C(0)); goto L3;
L3: if (s8 < UINT64_C(9223372036854775808)) goto L5; goto L4;
L4: s8 = s8 + (*a1); goto L5;
L5: if (s8 < (*a1)) goto L6; goto L20;
L6: if (vv_local_23_vive_jls_regular_encode_p_1(&(*a2), &(*a3), &(*a4), &(*a5), &s11)) goto L7; goto L20;
L7: s9 = (*a1) + UINT64_C(1); goto L8;
L8: s9 = s9 >> (UINT64_C(1) & 63); goto L9;
L9: if (s8 < s9) goto L10; goto L14;
L10: (*a6) = s8; goto L11;
L11: (*a7) = s8 << (UINT64_C(1) & 63); goto L12;
L12: (*a7) = (*a7) + s11; goto L13;
L13: return true;
L14: s10 = (*a1) - s8; goto L15;
L15: (*a6) = s8 - (*a1); goto L16;
L16: (*a7) = s10 << (UINT64_C(1) & 63); goto L17;
L17: (*a7) = (*a7) - UINT64_C(1); goto L18;
L18: (*a7) = (*a7) - s11; goto L19;
L19: return true;
L20: return false;
}

static inline bool vv_local_23_vive_jls_regular_encode_p_1(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3, uint64_t *restrict a4) {
  uint64_t s5;
  uint64_t s6;
  goto L0;
L0: (*a4) = UINT64_C(0); goto L1;
L1: if ((*a2) == UINT64_C(0)) goto L2; goto L9;
L2: if ((*a3) == UINT64_C(0)) goto L3; goto L9;
L3: s5 = vv_local_23_vive_jls_regular_encode_ashr32((*a1), UINT64_C(0)); goto L4;
L4: if (s5 < UINT64_C(9223372036854775808)) goto L9; goto L5;
L5: s6 = UINT64_C(0) - s5; goto L6;
L6: s6 = s6 << (UINT64_C(1) & 63); goto L7;
L7: if ((*a0) <= s6) goto L8; goto L9;
L8: (*a4) = UINT64_C(1); goto L9;
L9: return true;
}

static inline bool vive_jls_regular_encode(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t *result0, uint64_t *result1) {
  if (!vv_byte_range_valid(result0, sizeof *result0)) return false;
  if (vv_byte_ranges_overlap(result0, sizeof *result0, result1, sizeof *result1)) return false;
  if (!vv_byte_range_valid(result1, sizeof *result1)) return false;
  uint64_t x6;
  uint64_t x7;
  if (!vv_local_23_vive_jls_regular_encode_p_0(&x0, &x1, &x2, &x3, &x4, &x5, &x6, &x7)) return false;
  *result0 = x6;
  *result1 = x7;
  return true;
}
