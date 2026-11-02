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
} vv_p_0_joined_20_frame;
static void *vv_p_0_joined_20(void *arg) {
  vv_p_0_joined_20_frame *frame = arg;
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
L0: s12 = (*a3); goto L1;
L1: s13 = (*a5); goto L2;
L2: s14 = (*a5); goto L3;
L3: s15 = (*a5) ^ UINT64_C(123); goto L4;
L4: s16 = UINT64_C(116); goto L5;
L5: s17 = UINT64_C(144); goto L6;
L6: {
const uint64_t bytes = (*a0).len;
if (bytes <= INT64_MAX) {
const uint64_t pos = s12, limit = (*a4);
if (pos < limit) {
const uint64_t tail = pos <= bytes ? bytes - pos : 0;
if (tail >= UINT64_C(6)) {
const uint64_t visit = limit - 1 - pos;
const uint64_t room = tail - UINT64_C(6);
const uint64_t last = visit < room ? visit : room;
const uint64_t skip = last / UINT64_C(6) * UINT64_C(6);
{
const uint8_t *row = (*a0).data + (size_t)(pos + skip);
s12 = pos + skip;
s12 = s12 + UINT64_C(2);
{
#ifdef VV_LITTLE_WORD
    uint32_t in_element;
    (memcpy)(&in_element, row + UINT64_C(2), sizeof in_element);
    uint64_t value = VV_LITTLE_WORD(32, in_element);
#else
    uint64_t value = (uint64_t)(row + UINT64_C(2))[0] | ((uint64_t)(row + UINT64_C(2))[1] << 8) | ((uint64_t)(row + UINT64_C(2))[2] << 16) | ((uint64_t)(row + UINT64_C(2))[3] << 24);
#endif
s13 = value;
}
s12 = s12 + UINT64_C(4);
}
}
}
}
}
L6_record_scalar: if (s12 < (*a4)) goto L7; goto L12;
L7: {
  const uint64_t offset = s12;
  if ((*a0).len < 2 || offset > (*a0).len - 2) goto L14;
#ifdef VV_BIG_WORD
    uint16_t in_element;
    (memcpy)(&in_element, (*a0).data + offset, sizeof in_element);
    uint64_t value = VV_BIG_WORD(16, in_element);
#else
    uint64_t value = ((uint64_t)((*a0).data + offset)[0] << 8) | (uint64_t)((*a0).data + offset)[1];
#endif
  s13 = value; goto L8;
}
L8: s12 = s12 + UINT64_C(2); goto L9;
L9: {
  const uint64_t offset = s12;
  if ((*a0).len < 4 || offset > (*a0).len - 4) goto L16;
#ifdef VV_LITTLE_WORD
    uint32_t in_element;
    (memcpy)(&in_element, (*a0).data + offset, sizeof in_element);
    uint64_t value = VV_LITTLE_WORD(32, in_element);
#else
    uint64_t value = (uint64_t)((*a0).data + offset)[0] | ((uint64_t)((*a0).data + offset)[1] << 8) | ((uint64_t)((*a0).data + offset)[2] << 16) | ((uint64_t)((*a0).data + offset)[3] << 24);
#endif
  s13 = value; goto L10;
}
L10: s12 = s12 + UINT64_C(4); goto L11;
L11: goto L6_record_scalar;
L12: s19 = UINT64_C(0); goto L13;
L13: goto L18;
L14: s19 = UINT64_C(4); goto L15;
L15: goto L18;
L16: s19 = UINT64_C(8); goto L17;
L17: goto L18;
L18: s14 = s14 ^ s13; goto L19;
L19: if ((*a6) == UINT64_C(0)) goto L34; goto L20;
L20: {
  vv_p_0_joined_20_frame frame = { (*a1), &(s14), s16, false };
  pthread_t thread;
  if (pthread_create(&thread, NULL, vv_p_0_joined_20, &frame)) goto L32;
  bool right_ok = vv_p_1((*a2), &(s15), s17);
  if (pthread_join(thread, NULL)) abort();
  if (frame.ok) { if (right_ok) goto L24; goto L26; }
  if (right_ok) goto L28; goto L30;
}
L24: s18 = UINT64_C(3); goto L25;
L25: goto L36;
L26: s18 = UINT64_C(1); goto L27;
L27: goto L36;
L28: s18 = UINT64_C(2); goto L29;
L29: goto L36;
L30: s18 = UINT64_C(0); goto L31;
L31: goto L36;
L32: s18 = UINT64_C(255); goto L33;
L33: goto L36;
L34: s18 = UINT64_C(16); goto L35;
L35: goto L36;
L36: s12 = (*a3); goto L37;
L37: s13 = s15; goto L38;
L38: {
const uint64_t bytes = (*a1).len;
if (bytes <= INT64_MAX) {
const uint64_t pos = s12, limit = (*a4);
if (pos < limit) {
const uint64_t tail = pos <= bytes ? bytes - pos : 0;
if (tail >= UINT64_C(6)) {
const uint64_t visit = limit - 1 - pos;
const uint64_t room = tail - UINT64_C(6);
const uint64_t last = visit < room ? visit : room;
const uint64_t skip = last / UINT64_C(6) * UINT64_C(6);
{
const uint8_t *row = (*a1).data + (size_t)(pos + skip);
s12 = pos + skip;
s12 = s12 + UINT64_C(2);
{
#ifdef VV_LITTLE_WORD
    uint32_t in_element;
    (memcpy)(&in_element, row + UINT64_C(2), sizeof in_element);
    uint64_t value = VV_LITTLE_WORD(32, in_element);
#else
    uint64_t value = (uint64_t)(row + UINT64_C(2))[0] | ((uint64_t)(row + UINT64_C(2))[1] << 8) | ((uint64_t)(row + UINT64_C(2))[2] << 16) | ((uint64_t)(row + UINT64_C(2))[3] << 24);
#endif
s13 = value;
}
s12 = s12 + UINT64_C(4);
}
}
}
}
}
L38_record_scalar: if (s12 < (*a4)) goto L39; goto L44;
L39: {
  const uint64_t offset = s12;
  if ((*a1).len < 2 || offset > (*a1).len - 2) goto L46;
#ifdef VV_BIG_WORD
    uint16_t in_element;
    (memcpy)(&in_element, (*a1).data + offset, sizeof in_element);
    uint64_t value = VV_BIG_WORD(16, in_element);
#else
    uint64_t value = ((uint64_t)((*a1).data + offset)[0] << 8) | (uint64_t)((*a1).data + offset)[1];
#endif
  s13 = value; goto L40;
}
L40: s12 = s12 + UINT64_C(2); goto L41;
L41: {
  const uint64_t offset = s12;
  if ((*a1).len < 4 || offset > (*a1).len - 4) goto L48;
#ifdef VV_LITTLE_WORD
    uint32_t in_element;
    (memcpy)(&in_element, (*a1).data + offset, sizeof in_element);
    uint64_t value = VV_LITTLE_WORD(32, in_element);
#else
    uint64_t value = (uint64_t)((*a1).data + offset)[0] | ((uint64_t)((*a1).data + offset)[1] << 8) | ((uint64_t)((*a1).data + offset)[2] << 16) | ((uint64_t)((*a1).data + offset)[3] << 24);
#endif
  s13 = value; goto L42;
}
L42: s12 = s12 + UINT64_C(4); goto L43;
L43: goto L38_record_scalar;
L44: s19 = UINT64_C(0); goto L45;
L45: goto L50;
L46: s19 = UINT64_C(4); goto L47;
L47: goto L50;
L48: s19 = UINT64_C(8); goto L49;
L49: goto L50;
L50: (*a7) = s18 * UINT64_C(16); goto L51;
L51: (*a7) = (*a7) + s19; goto L52;
L52: (*a8) = s12; goto L53;
L53: (*a9) = s13; goto L54;
L54: (*a10) = s14; goto L55;
L55: (*a11) = s15; goto L56;
L56: return true;
}

static inline bool vv_p_1(const vv_bytes a0, uint64_t *restrict a1, uint64_t a2) {
  goto L0;
L0: if ((*a1) < a2) goto L1; goto L3;
L1: if (!(UINT64_C(0) < a0.len)) goto L3; (*a1) = a0.data[UINT64_C(0)]; goto L2;
L2: return true;
L3: (*a1) = (*a1) ^ UINT64_C(37); goto L4;
L4: return false;
}

bool vive_two_loops(const uint8_t *p0, size_t n0, const uint8_t *p1, size_t n1, const uint8_t *p2, size_t n2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t *result0, uint64_t *result1, uint64_t *result2, uint64_t *result3, uint64_t *result4) {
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

