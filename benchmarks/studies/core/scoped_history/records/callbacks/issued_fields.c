#include "values.h"
#include <string.h>



static inline bool vv_p_0(const vv_bytes a0, uint64_t *restrict a1, uint64_t *restrict a2);

static inline bool vv_p_0(const vv_bytes a0, uint64_t *restrict a1, uint64_t *restrict a2) {
  uint64_t s3;
  uint64_t s4;
  if (a0.len < UINT64_C(12)) goto L5;
  goto L0;
L0: {
  const uint64_t offset = UINT64_C(0);
  if (a0.len < UINT64_C(4)) goto L5;
#ifdef VV_BIG_WORD
    uint32_t in_element;
    (memcpy)(&in_element, a0.data + offset, sizeof in_element);
    uint64_t value = VV_BIG_WORD(32, in_element);
#else
    uint64_t value = ((uint64_t)(a0.data + offset)[0] << 24) | ((uint64_t)(a0.data + offset)[1] << 16) | ((uint64_t)(a0.data + offset)[2] << 8) | (uint64_t)(a0.data + offset)[3];
#endif
  s3 = value; goto L1;
}
L1: {
  const uint64_t offset = UINT64_C(4);
  if (a0.len < UINT64_C(12)) goto L5;
#ifdef VV_BIG_WORD
    uint64_t in_element;
    (memcpy)(&in_element, a0.data + offset, sizeof in_element);
    uint64_t value = VV_BIG_WORD(64, in_element);
#else
    uint64_t value = ((uint64_t)(a0.data + offset)[0] << 56) | ((uint64_t)(a0.data + offset)[1] << 48) | ((uint64_t)(a0.data + offset)[2] << 40) | ((uint64_t)(a0.data + offset)[3] << 32) | ((uint64_t)(a0.data + offset)[4] << 24) | ((uint64_t)(a0.data + offset)[5] << 16) | ((uint64_t)(a0.data + offset)[6] << 8) | (uint64_t)(a0.data + offset)[7];
#endif
  s4 = value; goto L2;
}
L2: (*a1) = s3; goto L3;
L3: (*a2) = s4; goto L4;
L4: return true;
L5: return false;
}

bool vive_vector_link_fields(const uint8_t *p0, size_t n0, uint64_t *result0, uint64_t *result1) {
  if (!vv_byte_range_valid(result0, sizeof *result0)) return false;
  if (vv_byte_ranges_overlap(result0, sizeof *result0, result1, sizeof *result1)) return false;
  if (!vv_byte_range_valid(result1, sizeof *result1)) return false;
  if (!vv_byte_range_valid(p0, n0) || vv_byte_ranges_overlap(p0, n0, result0, sizeof *result0) || vv_byte_ranges_overlap(p0, n0, result1, sizeof *result1)) return false;
  vv_bytes x0 = { p0, n0 };
  uint64_t x1;
  uint64_t x2;
  if (!vv_p_0(x0, &x1, &x2)) return false;
  *result0 = x1;
  *result1 = x2;
  return true;
}

