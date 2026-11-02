#include "values.h"
#include <string.h>



static inline
#if defined(__clang__) && defined(__x86_64__) && UINTPTR_MAX == UINT64_MAX && defined(__OPTIMIZE__) && !defined(__OPTIMIZE_SIZE__)
__attribute__((always_inline))
#endif
bool vv_p_0(const vv_mutbytes a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3, uint64_t *restrict a4);

static inline bool vv_p_0_range(const vv_mutbytes a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3, uint64_t *restrict a4) {
  uint64_t s5;
  uint64_t s6;
  uint64_t s7;
  goto L0;
L0: s5 = (*a1); goto L1;
L1: s6 = (*a3); goto L2;
L2: 
#if defined(__OPTIMIZE__) && !defined(__OPTIMIZE_SIZE__)
if (s5 >= (*a2)) goto L8;
if ((*a2) - s5 >= 8 && (*a2) <= a0.len && s6 <= a0.len && (*a2) - s5 <= a0.len - s6) {
  const uint64_t n = (*a2) - s5;
  const uint8_t *from = a0.data + s5;
  uint8_t *to = a0.data + s6;
  if (from == to) {
    s7 = from[n-1];
  } else if (s6 >= s5 + n || s5 >= s6 + n) {
    s7 = from[n-1];
    vv_copy_disjoint(to, from, n);
  } else if (n >= 64 && s6 > s5) {
    vv_copy_periodic(to, from, s6 - s5, n);
    s7 = to[n-1];
  } else {
    for (size_t k = 0; k < n; ++k) {
      s7 = from[k]; to[k] = (uint8_t)s7;
    }
  }
  s5 += n; s6 += n;
goto L8;
}
goto L3;
L2_copy_scalar:
if (s5 < (*a2)) goto L3; goto L8;
#else
if (s5 < (*a2)) goto L3; goto L8;
#endif
L3: s7 = a0.data[s5]; goto L4;
L4: if (!(s6 < a0.len && s7 <= UINT8_MAX)) goto L10; a0.data[s6] = (uint8_t)s7; goto L5;
L5: s5 = s5 + UINT64_C(1); goto L6;
L6: s6 = s6 + UINT64_C(1); goto L7;
L7: 
#if defined(__OPTIMIZE__) && !defined(__OPTIMIZE_SIZE__)
goto L2_copy_scalar;
#else
goto L2;
#endif
L8: (*a4) = s6; goto L9;
L9: return true;
L10: return false;
}

static inline
#if defined(__clang__) && defined(__x86_64__) && UINTPTR_MAX == UINT64_MAX && defined(__OPTIMIZE__) && !defined(__OPTIMIZE_SIZE__)
__attribute__((always_inline))
#endif
bool vv_p_0(const vv_mutbytes a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3, uint64_t *restrict a4) {
  uint64_t s5;
  uint64_t s6;
  uint64_t s7;
  if ((*a2) <= a0.len) return vv_p_0_range(a0, a1, a2, a3, a4);
  goto L0;
L0: s5 = (*a1); goto L1;
L1: s6 = (*a3); goto L2;
L2: 
#if defined(__OPTIMIZE__) && !defined(__OPTIMIZE_SIZE__)
if (s5 >= (*a2)) goto L8;
if ((*a2) - s5 >= 8 && (*a2) <= a0.len && s6 <= a0.len && (*a2) - s5 <= a0.len - s6) {
  const uint64_t n = (*a2) - s5;
  const uint8_t *from = a0.data + s5;
  uint8_t *to = a0.data + s6;
  if (from == to) {
    s7 = from[n-1];
  } else if (s6 >= s5 + n || s5 >= s6 + n) {
    s7 = from[n-1];
    vv_copy_disjoint(to, from, n);
  } else if (n >= 64 && s6 > s5) {
    vv_copy_periodic(to, from, s6 - s5, n);
    s7 = to[n-1];
  } else {
    for (size_t k = 0; k < n; ++k) {
      s7 = from[k]; to[k] = (uint8_t)s7;
    }
  }
  s5 += n; s6 += n;
goto L8;
}
goto L3;
L2_copy_scalar:
if (s5 < (*a2)) goto L3; goto L8;
#else
if (s5 < (*a2)) goto L3; goto L8;
#endif
L3: if (!(s5 < a0.len)) goto L10; s7 = a0.data[s5]; goto L4;
L4: if (!(s6 < a0.len && s7 <= UINT8_MAX)) goto L10; a0.data[s6] = (uint8_t)s7; goto L5;
L5: s5 = s5 + UINT64_C(1); goto L6;
L6: s6 = s6 + UINT64_C(1); goto L7;
L7: 
#if defined(__OPTIMIZE__) && !defined(__OPTIMIZE_SIZE__)
goto L2_copy_scalar;
#else
goto L2;
#endif
L8: (*a4) = s6; goto L9;
L9: return true;
L10: return false;
}

bool vive_regolith_expand(uint8_t *p0, size_t n0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t *result) {
  if (!vv_byte_range_valid(result, sizeof *result)) return false;
  if (!vv_byte_range_valid(p0, n0) || vv_byte_ranges_overlap(p0, n0, result, sizeof *result)) return false;
  vv_mutbytes x0 = { p0, n0 };
  uint64_t x4;
  if (!vv_p_0(x0, &x1, &x2, &x3, &x4)) return false;
  *result = x4;
  return true;
}

