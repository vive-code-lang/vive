#include "values.h"
#include <string.h>



static inline bool vv_p_0(const vv_bytes a0, const vv_bytes a1, uint64_t *restrict a2, uint64_t a3, uint64_t *restrict a4);

static inline bool vv_p_0(const vv_bytes a0, const vv_bytes a1, uint64_t *restrict a2, uint64_t a3, uint64_t *restrict a4) {
  uint64_t s5;
  uint64_t s6;
  goto L0;
L0: {
const uint64_t bytes = a0.len;
if (bytes <= INT64_MAX) {
const uint64_t pos = (*a2), limit = a3;
if (pos < limit) {
const uint64_t tail = pos <= bytes ? bytes - pos : 0;
if (tail >= UINT64_C(6)) {
const uint64_t visit = limit - 1 - pos;
const uint64_t room = tail - UINT64_C(6);
const uint64_t last = visit < room ? visit : room;
const uint64_t skip = last / UINT64_C(6) * UINT64_C(6);
{
const uint8_t *row = a0.data + (size_t)(pos + skip);
(*a2) = pos + skip;
{
#ifdef VV_BIG_WORD
    uint16_t in_element;
    (memcpy)(&in_element, row + UINT64_C(0), sizeof in_element);
    uint64_t value = VV_BIG_WORD(16, in_element);
#else
    uint64_t value = ((uint64_t)(row + UINT64_C(0))[0] << 8) | (uint64_t)(row + UINT64_C(0))[1];
#endif
s5 = value;
}
s6 = (*a2) + UINT64_C(2);
{
#ifdef VV_LITTLE_WORD
    uint32_t in_element;
    (memcpy)(&in_element, row + UINT64_C(2), sizeof in_element);
    uint64_t value = VV_LITTLE_WORD(32, in_element);
#else
    uint64_t value = (uint64_t)(row + UINT64_C(2))[0] | ((uint64_t)(row + UINT64_C(2))[1] << 8) | ((uint64_t)(row + UINT64_C(2))[2] << 16) | ((uint64_t)(row + UINT64_C(2))[3] << 24);
#endif
s5 = value;
}
(*a2) = (*a2) + UINT64_C(6);
}
}
}
}
}
L0_record_scalar: if ((*a2) < a3) goto L1; goto L10;
L1: {
  const uint64_t offset = (*a2);
  if (a0.len < 2 || offset > a0.len - 2) goto L6;
#ifdef VV_BIG_WORD
    uint16_t in_element;
    (memcpy)(&in_element, a0.data + offset, sizeof in_element);
    uint64_t value = VV_BIG_WORD(16, in_element);
#else
    uint64_t value = ((uint64_t)(a0.data + offset)[0] << 8) | (uint64_t)(a0.data + offset)[1];
#endif
  s5 = value; goto L2;
}
L2: s6 = (*a2) + UINT64_C(2); goto L3;
L3: {
  const uint64_t offset = s6;
  if (a0.len < 4 || offset > a0.len - 4) goto L8;
#ifdef VV_LITTLE_WORD
    uint32_t in_element;
    (memcpy)(&in_element, a0.data + offset, sizeof in_element);
    uint64_t value = VV_LITTLE_WORD(32, in_element);
#else
    uint64_t value = (uint64_t)(a0.data + offset)[0] | ((uint64_t)(a0.data + offset)[1] << 8) | ((uint64_t)(a0.data + offset)[2] << 16) | ((uint64_t)(a0.data + offset)[3] << 24);
#endif
  s5 = value; goto L4;
}
L4: (*a2) = (*a2) + UINT64_C(6); goto L5;
L5: goto L0_record_scalar;
L6: (*a4) = (*a2); goto L7;
L7: return true;
L8: (*a4) = s5; goto L9;
L9: return true;
L10: (*a4) = UINT64_C(1); goto L11;
L11: return true;
}

bool vive_root_partial(const uint8_t *p0, size_t n0, const uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t *result) {
  if (!vv_byte_range_valid(result, sizeof *result)) return false;
  if (!vv_byte_range_valid(p0, n0) || vv_byte_ranges_overlap(p0, n0, result, sizeof *result)) return false;
  if (!vv_byte_range_valid(p1, n1) || vv_byte_ranges_overlap(p1, n1, result, sizeof *result)) return false;
  vv_bytes x0 = { p0, n0 };
  vv_bytes x1 = { p1, n1 };
  uint64_t x4;
  if (!vv_p_0(x0, x1, &x2, x3, &x4)) return false;
  *result = x4;
  return true;
}

