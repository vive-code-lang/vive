#include "values.h"
#include <string.h>


static inline bool vv_local_17_vive_limit_action_p_0(const vv_span *restrict a0, uint64_t *restrict a1);

static inline bool vv_local_17_vive_limit_action_p_0(const vv_span *restrict a0, uint64_t *restrict a1) {
  uint64_t s2;
  uint64_t s3;
  uint64_t s4;
  uint64_t s5;
  uint64_t s6;
  goto L0;
L0: if (UINT64_C(4) < (*a0).len) { s2 = (*a0).data[UINT64_C(0)]; s3 = (*a0).data[UINT64_C(1)]; s4 = (*a0).data[UINT64_C(2)]; s5 = (*a0).data[UINT64_C(3)]; s6 = (*a0).data[UINT64_C(4)]; goto L5; } if (!(UINT64_C(0) < (*a0).len)) goto L12; s2 = (*a0).data[UINT64_C(0)]; goto L1;
L1: if (!(UINT64_C(1) < (*a0).len)) goto L12; s3 = (*a0).data[UINT64_C(1)]; goto L2;
L2: if (!(UINT64_C(2) < (*a0).len)) goto L12; s4 = (*a0).data[UINT64_C(2)]; goto L3;
L3: if (!(UINT64_C(3) < (*a0).len)) goto L12; s5 = (*a0).data[UINT64_C(3)]; goto L4;
L4: if (!(UINT64_C(4) < (*a0).len)) goto L12; s6 = (*a0).data[UINT64_C(4)]; goto L5;
L5: if (s2 == UINT64_C(0)) goto L9; goto L6;
L6: if (s6 < s3) goto L9; goto L7;
L7: (*a1) = UINT64_C(0); goto L8;
L8: return true;
L9: s5 = s5 + UINT64_C(1); goto L10;
L10: (*a1) = vv_select(s5 <= s4, UINT64_C(1), UINT64_C(2)); goto L11;
L11: return true;
L12: return false;
}

static inline bool vive_limit_action(const uint64_t *p0, size_t n0, uint64_t *result) {
  if (!vv_byte_range_valid(result, sizeof *result)) return false;
  size_t b0;
  if (!vv_word_span_required(p0, n0, UINT64_C(4), &b0)) return false;
  if (!vv_byte_range_valid(p0, b0) || vv_byte_ranges_overlap(p0, b0, result, sizeof *result)) return false;
  vv_span x0 = { p0, n0 };
  uint64_t x1;
  if (!vv_local_17_vive_limit_action_p_0(&x0, &x1)) return false;
  *result = x1;
  return true;
}



static inline bool vv_local_18_vive_backward_next_p_0(const vv_span *restrict a0, uint64_t *restrict a1);

static inline bool vv_local_18_vive_backward_next_p_0(const vv_span *restrict a0, uint64_t *restrict a1) {
  uint64_t s2;
  uint64_t s3;
  uint64_t s4;
  uint64_t s5;
  goto L0;
L0: if (UINT64_C(3) < (*a0).len) { s2 = (*a0).data[UINT64_C(0)]; s3 = (*a0).data[UINT64_C(1)]; s4 = (*a0).data[UINT64_C(2)]; s5 = (*a0).data[UINT64_C(3)]; goto L4; } if (!(UINT64_C(0) < (*a0).len)) goto L13; s2 = (*a0).data[UINT64_C(0)]; goto L1;
L1: if (!(UINT64_C(1) < (*a0).len)) goto L13; s3 = (*a0).data[UINT64_C(1)]; goto L2;
L2: if (!(UINT64_C(2) < (*a0).len)) goto L13; s4 = (*a0).data[UINT64_C(2)]; goto L3;
L3: if (!(UINT64_C(3) < (*a0).len)) goto L13; s5 = (*a0).data[UINT64_C(3)]; goto L4;
L4: if (s2 == UINT64_C(0)) goto L5; goto L7;
L5: (*a1) = vv_select(s4 == UINT64_C(0), UINT64_C(1), UINT64_C(0)); goto L6;
L6: return true;
L7: if (s3 == UINT64_C(1)) goto L11; goto L8;
L8: if (s3 == UINT64_C(0)) goto L9; goto L13;
L9: (*a1) = vv_select(s5 == UINT64_C(0), UINT64_C(3), UINT64_C(2)); goto L10;
L10: return true;
L11: (*a1) = UINT64_C(3); goto L12;
L12: return true;
L13: return false;
}

static inline bool vive_backward_next(const uint64_t *p0, size_t n0, uint64_t *result) {
  if (!vv_byte_range_valid(result, sizeof *result)) return false;
  size_t b0;
  if (!vv_word_span_required(p0, n0, UINT64_C(3), &b0)) return false;
  if (!vv_byte_range_valid(p0, b0) || vv_byte_ranges_overlap(p0, b0, result, sizeof *result)) return false;
  vv_span x0 = { p0, n0 };
  uint64_t x1;
  if (!vv_local_18_vive_backward_next_p_0(&x0, &x1)) return false;
  *result = x1;
  return true;
}
