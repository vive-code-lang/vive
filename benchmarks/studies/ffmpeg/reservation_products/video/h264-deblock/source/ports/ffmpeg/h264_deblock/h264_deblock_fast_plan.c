#include "values.h"
#include <string.h>



static inline bool vv_p_0(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3, uint64_t *restrict a4, uint64_t *restrict a5, uint64_t *restrict a6);

static inline bool vv_p_0(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3, uint64_t *restrict a4, uint64_t *restrict a5, uint64_t *restrict a6) {
  uint64_t s7;
  uint64_t s8;
  uint64_t s9;
  uint64_t s10;
  uint64_t s11;
  goto L0;
L0: s7 = (*a0) * UINT64_C(5); goto L1;
L1: s7 = s7 >> (UINT64_C(5) & 63); goto L2;
L2: s7 = s7 & UINT64_C(1); goto L3;
L3: s7 = s7 * UINT64_C(3); goto L4;
L4: s8 = (*a0) >> (UINT64_C(4) & 63); goto L5;
L5: (*a6) = s7 | s8; goto L6;
L6: s11 = (*a1) * UINT64_C(5); goto L7;
L7: s11 = s11 >> (UINT64_C(5) & 63); goto L8;
L8: (*a5) = (*a6) >> (UINT64_C(1) & 63); goto L9;
L9: (*a5) = (*a5) & s11; goto L10;
L10: (*a5) = (*a5) & UINT64_C(1); goto L11;
L11: (*a5) = (*a5) * UINT64_C(3); goto L12;
L12: (*a4) = (*a0) >> (UINT64_C(24) & 63); goto L13;
L13: (*a4) = (*a4) + UINT64_C(1); goto L14;
L14: s9 = (*a0) & UINT64_C(8); goto L15;
L15: s10 = (*a2) & UINT64_C(15); goto L16;
L16: (*a3) = UINT64_C(4); goto L17;
L17: if (s9 == UINT64_C(0)) goto L19; goto L18;
L18: (*a3) = vv_select(s10 == UINT64_C(0), UINT64_C(1), UINT64_C(4)); goto L19;
L19: return true;
}

bool vive_h264_deblock_fast_plan(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result0, uint64_t *result1, uint64_t *result2, uint64_t *result3) {
  if (!vv_byte_range_valid(result0, sizeof *result0)) return false;
  if (vv_byte_ranges_overlap(result0, sizeof *result0, result1, sizeof *result1)) return false;
  if (vv_byte_ranges_overlap(result0, sizeof *result0, result2, sizeof *result2)) return false;
  if (vv_byte_ranges_overlap(result0, sizeof *result0, result3, sizeof *result3)) return false;
  if (!vv_byte_range_valid(result1, sizeof *result1)) return false;
  if (vv_byte_ranges_overlap(result1, sizeof *result1, result2, sizeof *result2)) return false;
  if (vv_byte_ranges_overlap(result1, sizeof *result1, result3, sizeof *result3)) return false;
  if (!vv_byte_range_valid(result2, sizeof *result2)) return false;
  if (vv_byte_ranges_overlap(result2, sizeof *result2, result3, sizeof *result3)) return false;
  if (!vv_byte_range_valid(result3, sizeof *result3)) return false;
  uint64_t x3;
  uint64_t x4;
  uint64_t x5;
  uint64_t x6;
  if (!vv_p_0(&x0, &x1, &x2, &x3, &x4, &x5, &x6)) return false;
  *result0 = x3;
  *result1 = x4;
  *result2 = x5;
  *result3 = x6;
  return true;
}

