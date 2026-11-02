#include "values.h"
#include <string.h>

#include <pthread.h>



static inline bool vv_p_0(const vv_bytes *a0, const vv_bytes *a1, const vv_bytes *a2, uint64_t *restrict a3, uint64_t *restrict a4, uint64_t *restrict a5, uint64_t *restrict a6, uint64_t *restrict a7, uint64_t *restrict a8, uint64_t *restrict a9, uint64_t *restrict a10, uint64_t *restrict a11);
static inline bool vv_p_1(const vv_bytes a0, uint64_t *restrict a1, uint64_t a2);

typedef struct {
  vv_bytes s0;
  uint64_t *s1;
  uint64_t s2;
  bool ok;
} vv_p_0_joined_22_frame;
static void *vv_p_0_joined_22(void *arg) {
  vv_p_0_joined_22_frame *frame = arg;
  if (pthread_setcancelstate(PTHREAD_CANCEL_DISABLE, NULL)) abort();
  frame->ok = vv_p_1(frame->s0, frame->s1, frame->s2);
  return NULL;
}

static inline bool vv_p_0(const vv_bytes *a0, const vv_bytes *a1, const vv_bytes *a2, uint64_t *restrict a3, uint64_t *restrict a4, uint64_t *restrict a5, uint64_t *restrict a6, uint64_t *restrict a7, uint64_t *restrict a8, uint64_t *restrict a9, uint64_t *restrict a10, uint64_t *restrict a11) {
  uint64_t s12;
  uint64_t s13;
  uint64_t s14;
  uint64_t s15;
  uint64_t s16;
  uint64_t s17;
  uint64_t s18;
  uint64_t s19;
  goto L0;
L0: s12 = (*a5); goto L1;
L1: s13 = (*a5) ^ UINT64_C(123); goto L2;
L2: s14 = UINT64_C(116); goto L3;
L3: s15 = UINT64_C(144); goto L4;
L4: s17 = (*a3); goto L5;
L5: s18 = (*a5); goto L6;
L6: if ((*a6) == UINT64_C(0)) goto L7; goto L21;
L7: {
const uint64_t bytes = (*a0).len;
if (bytes <= INT64_MAX) {
const uint64_t pos = s17, limit = (*a4);
if (pos >= limit) { const uint64_t value_7 = UINT64_C(1); const uint64_t value_8 = (*a3); const uint64_t value_9 = (*a5); const uint64_t value_10 = (*a5); const uint64_t value_11 = (*a5); (*a7) = value_7; (*a8) = value_8; (*a9) = value_9; (*a10) = value_10; (*a11) = value_11; return true; }
const uint64_t distance = limit - pos;
const uint64_t tail = pos <= bytes ? bytes - pos : 0;
if (limit == bytes ? (distance % UINT64_C(6)) == 0 : (tail >= UINT64_C(6) && ((distance - 1) / UINT64_C(6)) * UINT64_C(6) <= tail - UINT64_C(6))) { const uint64_t value_7 = UINT64_C(1); const uint64_t value_8 = (*a3); const uint64_t value_9 = (*a5); const uint64_t value_10 = (*a5); const uint64_t value_11 = (*a5); (*a7) = value_7; (*a8) = value_8; (*a9) = value_9; (*a10) = value_10; (*a11) = value_11; return true; }
{ const uint64_t value_7 = UINT64_C(0); const uint64_t value_8 = (*a3); const uint64_t value_9 = (*a5); const uint64_t value_10 = (*a5); const uint64_t value_11 = (*a5); (*a7) = value_7; (*a8) = value_8; (*a9) = value_9; (*a10) = value_10; (*a11) = value_11; return true; }
}
}
L7_record_scalar: if (s17 < (*a4)) goto L8; goto L13;
L8: {
  const uint64_t offset = s17;
  if ((*a0).len < 2 || offset > (*a0).len - 2) goto L15;
#ifdef VV_BIG_WORD
    uint16_t in_element;
    (memcpy)(&in_element, (*a0).data + offset, sizeof in_element);
    uint64_t value = VV_BIG_WORD(16, in_element);
#else
    uint64_t value = ((uint64_t)((*a0).data + offset)[0] << 8) | (uint64_t)((*a0).data + offset)[1];
#endif
  s18 = value; goto L9;
}
L9: s17 = s17 + UINT64_C(2); goto L10;
L10: {
  const uint64_t offset = s17;
  if ((*a0).len < 4 || offset > (*a0).len - 4) goto L15;
#ifdef VV_LITTLE_WORD
    uint32_t in_element;
    (memcpy)(&in_element, (*a0).data + offset, sizeof in_element);
    uint64_t value = VV_LITTLE_WORD(32, in_element);
#else
    uint64_t value = (uint64_t)((*a0).data + offset)[0] | ((uint64_t)((*a0).data + offset)[1] << 8) | ((uint64_t)((*a0).data + offset)[2] << 16) | ((uint64_t)((*a0).data + offset)[3] << 24);
#endif
  s18 = value; goto L11;
}
L11: s17 = s17 + UINT64_C(4); goto L12;
L12: goto L7_record_scalar;
L13: (*a7) = UINT64_C(1); goto L14;
L14: goto L16;
L15: (*a7) = UINT64_C(0); goto L16;
L16: (*a8) = (*a3); goto L17;
L17: (*a9) = (*a5); goto L18;
L18: (*a10) = (*a5); goto L19;
L19: (*a11) = (*a5); goto L20;
L20: return true;
L21: if ((*a6) == UINT64_C(0)) goto L36; goto L22;
L22: {
  vv_p_0_joined_22_frame frame = { (*a1), &(s12), s14, false };
  pthread_t thread;
  if (pthread_create(&thread, NULL, vv_p_0_joined_22, &frame)) goto L34;
  bool right_ok = vv_p_1((*a2), &(s13), s15);
  if (pthread_join(thread, NULL)) abort();
  if (frame.ok) { if (right_ok) goto L26; goto L28; }
  if (right_ok) goto L30; goto L32;
}
L26: s19 = UINT64_C(3); goto L27;
L27: goto L38;
L28: s19 = UINT64_C(1); goto L29;
L29: goto L38;
L30: s19 = UINT64_C(2); goto L31;
L31: goto L38;
L32: s19 = UINT64_C(0); goto L33;
L33: goto L38;
L34: s19 = UINT64_C(255); goto L35;
L35: goto L38;
L36: s19 = UINT64_C(16); goto L37;
L37: goto L38;
L38: s16 = UINT64_C(0); goto L39;
L39: goto L40;
L40: (*a7) = s19 * UINT64_C(16); goto L41;
L41: (*a7) = (*a7) + s16; goto L42;
L42: (*a8) = s17; goto L43;
L43: (*a9) = s18; goto L44;
L44: (*a10) = s12; goto L45;
L45: (*a11) = s13; goto L46;
L46: return true;
}

static inline bool vv_p_1(const vv_bytes a0, uint64_t *restrict a1, uint64_t a2) {
  goto L0;
L0: if ((*a1) < a2) goto L1; goto L3;
L1: if (!(UINT64_C(0) < a0.len)) goto L3; (*a1) = a0.data[UINT64_C(0)]; goto L2;
L2: return true;
L3: (*a1) = (*a1) ^ UINT64_C(37); goto L4;
L4: return false;
}

bool vive_branch_join(const uint8_t *p0, size_t n0, const uint8_t *p1, size_t n1, const uint8_t *p2, size_t n2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t *result0, uint64_t *result1, uint64_t *result2, uint64_t *result3, uint64_t *result4) {
  vv_addr_range range_result0;
  if (!vv_addr_range_open(&range_result0, result0, sizeof *result0)) return false;
  vv_addr_range range_result1;
  if (!vv_addr_range_open(&range_result1, result1, sizeof *result1)) return false;
  vv_addr_range range_result2;
  if (!vv_addr_range_open(&range_result2, result2, sizeof *result2)) return false;
  vv_addr_range range_result3;
  if (!vv_addr_range_open(&range_result3, result3, sizeof *result3)) return false;
  vv_addr_range range_result4;
  if (!vv_addr_range_open(&range_result4, result4, sizeof *result4)) return false;
  vv_addr_range range_p0;
  if (!vv_addr_range_open(&range_p0, p0, n0)) return false;
  vv_addr_range range_p1;
  if (!vv_addr_range_open(&range_p1, p1, n1)) return false;
  vv_addr_range range_p2;
  if (!vv_addr_range_open(&range_p2, p2, n2)) return false;
  if (vv_addr_ranges_overlap(range_result0, range_result1)) return false;
  if (vv_addr_ranges_overlap(range_result0, range_result2)) return false;
  if (vv_addr_ranges_overlap(range_result0, range_result3)) return false;
  if (vv_addr_ranges_overlap(range_result0, range_result4)) return false;
  if (vv_addr_ranges_overlap(range_result1, range_result2)) return false;
  if (vv_addr_ranges_overlap(range_result1, range_result3)) return false;
  if (vv_addr_ranges_overlap(range_result1, range_result4)) return false;
  if (vv_addr_ranges_overlap(range_result2, range_result3)) return false;
  if (vv_addr_ranges_overlap(range_result2, range_result4)) return false;
  if (vv_addr_ranges_overlap(range_result3, range_result4)) return false;
  if (vv_addr_ranges_overlap(range_p0, range_result0)) return false;
  if (vv_addr_ranges_overlap(range_p0, range_result1)) return false;
  if (vv_addr_ranges_overlap(range_p0, range_result2)) return false;
  if (vv_addr_ranges_overlap(range_p0, range_result3)) return false;
  if (vv_addr_ranges_overlap(range_p0, range_result4)) return false;
  if (vv_addr_ranges_overlap(range_p1, range_result0)) return false;
  if (vv_addr_ranges_overlap(range_p1, range_result1)) return false;
  if (vv_addr_ranges_overlap(range_p1, range_result2)) return false;
  if (vv_addr_ranges_overlap(range_p1, range_result3)) return false;
  if (vv_addr_ranges_overlap(range_p1, range_result4)) return false;
  if (vv_addr_ranges_overlap(range_p2, range_result0)) return false;
  if (vv_addr_ranges_overlap(range_p2, range_result1)) return false;
  if (vv_addr_ranges_overlap(range_p2, range_result2)) return false;
  if (vv_addr_ranges_overlap(range_p2, range_result3)) return false;
  if (vv_addr_ranges_overlap(range_p2, range_result4)) return false;
  vv_bytes x0 = { p0, n0 };
  vv_bytes x1 = { p1, n1 };
  vv_bytes x2 = { p2, n2 };
  uint64_t x7;
  uint64_t x8;
  uint64_t x9;
  uint64_t x10;
  uint64_t x11;
  int prior;
  if (pthread_setcancelstate(PTHREAD_CANCEL_DISABLE, &prior)) return false;
  bool ok = !(!vv_p_0(&x0, &x1, &x2, &x3, &x4, &x5, &x6, &x7, &x8, &x9, &x10, &x11));
  if (ok) {
    *result0 = x7;
    *result1 = x8;
    *result2 = x9;
    *result3 = x10;
    *result4 = x11;
  }
  if (pthread_setcancelstate(prior, NULL)) abort();
  return ok;
}

