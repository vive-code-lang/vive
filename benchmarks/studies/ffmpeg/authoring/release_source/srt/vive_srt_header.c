#include "values.h"
#include <string.h>



static inline bool vv_p_0(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3, uint64_t *restrict a4);

static inline bool vv_p_0(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3, uint64_t *restrict a4) {
  goto L0;
L0: if ((*a0) == (*a1)) goto L2; goto L1;
L1: if ((*a0) == (*a2)) goto L2; goto L5;
L2: (*a3) = UINT64_C(1); goto L3;
L3: (*a4) = UINT64_C(1000); goto L4;
L4: return true;
L5: return false;
}

bool vive_srt_header(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result0, uint64_t *result1) {
  if (!vv_byte_range_valid(result0, sizeof *result0)) return false;
  if (vv_byte_ranges_overlap(result0, sizeof *result0, result1, sizeof *result1)) return false;
  if (!vv_byte_range_valid(result1, sizeof *result1)) return false;
  uint64_t x3;
  uint64_t x4;
  if (!vv_p_0(&x0, &x1, &x2, &x3, &x4)) return false;
  *result0 = x3;
  *result1 = x4;
  return true;
}

