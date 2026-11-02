#include "values.h"
#include <string.h>



static inline bool vv_p_0(const vv_bytes a0, uint64_t *restrict a1);

static inline bool vv_p_0(const vv_bytes a0, uint64_t *restrict a1) {
  uint64_t s2;
  uint64_t s3;
  uint64_t s4;
  goto L0;
L0: s2 = a0.len; goto L1;
L1: if (s2 == UINT64_C(0)) goto L11; goto L2;
L2: s3 = UINT64_C(0); goto L3;
L3: {
const uint64_t bytes = a0.len;
if (bytes <= INT64_MAX) {
const uint64_t pos = s3, limit = s2;
if (pos >= limit) { const uint64_t value_1 = UINT64_C(1); (*a1) = value_1; return true; }
const uint64_t distance = limit - pos;
const uint64_t tail = pos <= bytes ? bytes - pos : 0;
if (limit == bytes ? (distance % UINT64_C(12)) == 0 : (tail >= UINT64_C(12) && ((distance - 1) / UINT64_C(12)) * UINT64_C(12) <= tail - UINT64_C(12))) { const uint64_t value_1 = UINT64_C(1); (*a1) = value_1; return true; }
{ const uint64_t value_1 = UINT64_C(0); (*a1) = value_1; return true; }
}
}
L3_record_scalar: if (s3 < s2) goto L4; goto L9;
L4: {
  const uint64_t offset = s3;
  if (a0.len < 4 || offset > a0.len - 4) goto L11;
#ifdef VV_BIG_WORD
    uint32_t in_element;
    (memcpy)(&in_element, a0.data + offset, sizeof in_element);
    uint64_t value = VV_BIG_WORD(32, in_element);
#else
    uint64_t value = ((uint64_t)(a0.data + offset)[0] << 24) | ((uint64_t)(a0.data + offset)[1] << 16) | ((uint64_t)(a0.data + offset)[2] << 8) | (uint64_t)(a0.data + offset)[3];
#endif
  s4 = value; goto L5;
}
L5: s3 = s3 + UINT64_C(4); goto L6;
L6: {
  const uint64_t offset = s3;
  if (a0.len < 8 || offset > a0.len - 8) goto L11;
#ifdef VV_BIG_WORD
    uint64_t in_element;
    (memcpy)(&in_element, a0.data + offset, sizeof in_element);
    uint64_t value = VV_BIG_WORD(64, in_element);
#else
    uint64_t value = ((uint64_t)(a0.data + offset)[0] << 56) | ((uint64_t)(a0.data + offset)[1] << 48) | ((uint64_t)(a0.data + offset)[2] << 40) | ((uint64_t)(a0.data + offset)[3] << 32) | ((uint64_t)(a0.data + offset)[4] << 24) | ((uint64_t)(a0.data + offset)[5] << 16) | ((uint64_t)(a0.data + offset)[6] << 8) | (uint64_t)(a0.data + offset)[7];
#endif
  s4 = value; goto L7;
}
L7: s3 = s3 + UINT64_C(8); goto L8;
L8: goto L3_record_scalar;
L9: (*a1) = UINT64_C(1); goto L10;
L10: return true;
L11: (*a1) = UINT64_C(0); goto L12;
L12: return true;
}

bool vive_vector_link_layout(const uint8_t *p0, size_t n0, uint64_t *result) {
  if (!vv_byte_range_valid(result, sizeof *result)) return false;
  if (!vv_byte_range_valid(p0, n0) || vv_byte_ranges_overlap(p0, n0, result, sizeof *result)) return false;
  vv_bytes x0 = { p0, n0 };
  uint64_t x1;
  if (!vv_p_0(x0, &x1)) return false;
  *result = x1;
  return true;
}

