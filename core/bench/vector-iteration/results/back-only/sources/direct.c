#include "values.h"
#include <string.h>

typedef const uint64_t *vv_ref_1;
static inline void vv_drop_2(vv_buffer *p) {
  vv_buffer_free(p);
}

static inline bool vv_p_0(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2);
static inline bool vv_p_1(vv_buffer *restrict a0, uint64_t *restrict a1);
static inline bool vv_p_2(vv_buffer *restrict a0, uint64_t *restrict a1);
static inline bool vv_p_3(vv_buffer *restrict a0);
static inline bool vv_p_4(vv_buffer *restrict a0, uint64_t *restrict a1);
static inline bool vv_p_5(const vv_ref_1 *restrict a0, uint64_t *restrict a1);
static inline bool vv_p_6(uint64_t *restrict a0);
static inline bool vv_p_7(const vv_ref_1 *restrict a0, uint64_t *restrict a1);
static inline bool vv_p_8(uint64_t *restrict a0);

static inline bool vv_p_0(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2) {
  vv_ref_1 s3;
  uint64_t s4;
  uint64_t s5;
  uint64_t s6;
  vv_buffer s7;
  uint64_t s8;
  uint64_t s9;
  uint64_t s10;
  goto L0;
L0: if (vv_p_1(&s7, &(*a0))) goto L1; goto L29;
L1: s9 = UINT64_C(0); goto L2;
L2: if (s9 < (*a0)) goto L3; goto L9;
L3: s10 = s9 * UINT64_C(2654435761); goto L4;
L4: s10 = s10 + UINT64_C(109); goto L5;
L5: s8 = s10; goto L6;
L6: if (vv_p_2(&s7, &s8)) goto L7; goto L27;
L7: s9 = s9 + UINT64_C(1); goto L8;
L8: goto L2;
L9: s5 = UINT64_C(7); goto L10;
L10: s9 = UINT64_C(0); goto L11;
L11: if (s9 < (*a0)) goto L12; goto L22;
L12: if (vv_p_4(&s7, &s8)) goto L13; goto L28;
L13: s3 = &s8; goto L14;
L14: s4 = UINT64_C(0); goto L15;
L15: if (vv_p_5(&s3, &s4)) goto L16; goto L16;
L16:  goto L17;
L17:  goto L18;
L18: s5 = s5 * UINT64_C(33); goto L19;
L19: s5 = s5 + s4; goto L20;
L20: s9 = s9 + UINT64_C(1); goto L21;
L21: goto L11;
L22: s6 = s7.len; goto L23;
L23: s5 = s5 * UINT64_C(33); goto L24;
L24: (*a2) = s5 + s6; goto L25;
L25: vv_drop_2(&(s7)); goto L26;
L26: return true;
L27:  goto L28;
L28: vv_drop_2(&(s7)); goto L29;
L29: return false;
}

static inline bool vv_p_1(vv_buffer *restrict a0, uint64_t *restrict a1) {
  goto L0;
L0: if (vv_buffer_init(&(*a0), (*a1), sizeof(uint64_t))) goto L1; goto L2;
L1: return true;
L2: return false;
}

static inline bool vv_p_2(vv_buffer *restrict a0, uint64_t *restrict a1) {
  goto L0;
L0: if (vv_p_3(&(*a0))) goto L1; goto L3;
L1: if (!((*a0).len < (*a0).cap)) goto L3; ((uint64_t *)(*a0).data)[(*a0).len++] = (*a1); goto L2;
L2: return true;
L3: return false;
}

static inline bool vv_p_3(vv_buffer *restrict a0) {
  uint64_t s1;
  uint64_t s2;
  uint64_t s3;
  goto L0;
L0: s1 = (*a0).len; goto L1;
L1: s2 = (*a0).cap; goto L2;
L2: if (s1 < s2) goto L9; goto L3;
L3: if (s2 == UINT64_C(0)) goto L4; goto L6;
L4: s3 = UINT64_C(4); goto L5;
L5: goto L8;
L6: if (s2 <= UINT64_C(9223372036854775807)) goto L7; goto L10;
L7: s3 = s2 + s2; goto L8;
L8: if (vv_buffer_reserve(&(*a0), s3, sizeof(uint64_t))) goto L9; goto L10;
L9: return true;
L10: return false;
}

static inline bool vv_p_4(vv_buffer *restrict a0, uint64_t *restrict a1) {
  goto L0;
L0: if (!((*a0).len != 0)) goto L2; (*a1) = ((uint64_t *)(*a0).data)[--(*a0).len]; goto L1;
L1: return true;
L2: return false;
}

static inline bool vv_p_5(const vv_ref_1 *restrict a0, uint64_t *restrict a1) {
  goto L0;
L0: if (vv_p_6(&(*a1))) goto L1; goto L1;
L1: if (vv_p_7(&(*a0), &(*a1))) goto L2; goto L2;
L2: if (vv_p_8(&(*a1))) goto L3; goto L3;
L3: return true;
}

static inline bool vv_p_6(uint64_t *restrict a0) {
  goto L0;
L0: (*a0) = UINT64_C(14695981039346656037); goto L1;
L1: return true;
}

static inline bool vv_p_7(const vv_ref_1 *restrict a0, uint64_t *restrict a1) {
  uint64_t s2;
  goto L0;
L0: s2 = *(*a0); goto L1;
L1: (*a1) = (*a1) ^ s2; goto L2;
L2: (*a1) = (*a1) * UINT64_C(1099511628211); goto L3;
L3: return true;
}

static inline bool vv_p_8(uint64_t *restrict a0) {
  uint64_t s1;
  goto L0;
L0: s1 = (*a0) >> (UINT64_C(30) & 63); goto L1;
L1: (*a0) = (*a0) ^ s1; goto L2;
L2: (*a0) = (*a0) * UINT64_C(13787848793156543929); goto L3;
L3: s1 = (*a0) >> (UINT64_C(27) & 63); goto L4;
L4: (*a0) = (*a0) ^ s1; goto L5;
L5: (*a0) = (*a0) * UINT64_C(10723151780598845931); goto L6;
L6: s1 = (*a0) >> (UINT64_C(31) & 63); goto L7;
L7: (*a0) = (*a0) ^ s1; goto L8;
L8: return true;
}

bool vive_iter_words(uint64_t x0, uint64_t x1, uint64_t *result) {
  uint64_t x2;
  if (!vv_p_0(&x0, &x1, &x2)) return false;
  *result = x2;
  return true;
}

