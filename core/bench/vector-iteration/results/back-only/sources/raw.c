#include "values.h"
#include <string.h>

typedef const uint64_t *vv_ref_2;
static inline void vv_drop_1(vv_compact *p) {
  vv_buffer_free(&p->storage);
}
static inline void vv_drop_3(vv_buffer *p) {
  vv_buffer_free(p);
}

static inline bool vv_p_0(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2);
static inline bool vv_p_1(vv_buffer *restrict a0, uint64_t *restrict a1);
static inline bool vv_p_2(vv_buffer *restrict a0, uint64_t *restrict a1);
static inline bool vv_p_3(vv_buffer *restrict a0);
static inline bool vv_p_4(const vv_ref_2 *restrict a0, uint64_t *restrict a1);
static inline bool vv_p_5(uint64_t *restrict a0);
static inline bool vv_p_6(const vv_ref_2 *restrict a0, uint64_t *restrict a1);
static inline bool vv_p_7(uint64_t *restrict a0);
static inline bool vv_p_8(vv_compact *restrict a0, vv_buffer *restrict a1);

static inline bool vv_p_0(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2) {
  vv_compact s3;
  vv_ref_2 s4;
  uint64_t s5;
  uint64_t s6;
  uint64_t s7;
  vv_buffer s8;
  uint64_t s9;
  uint64_t s10;
  uint64_t s11;
  goto L0;
L0: if (vv_p_1(&s8, &(*a0))) goto L1; goto L33;
L1: s10 = UINT64_C(0); goto L2;
L2: if (s10 < (*a0)) goto L3; goto L9;
L3: s11 = s10 * UINT64_C(2654435761); goto L4;
L4: s11 = s11 + UINT64_C(109); goto L5;
L5: s9 = s11; goto L6;
L6: if (vv_p_2(&s8, &s9)) goto L7; goto L31;
L7: s10 = s10 + UINT64_C(1); goto L8;
L8: goto L2;
L9: s6 = UINT64_C(7); goto L10;
L10: s10 = UINT64_C(0); goto L11;
L11: s3 = (vv_compact){.storage = s8}; goto L12;
L12: if (s10 < (*a0)) goto L13; goto L23;
L13: if (!(s3.read < s3.storage.len)) goto L29; s9 = ((uint64_t *)s3.storage.data)[--s3.storage.len]; goto L14;
L14: s4 = &s9; goto L15;
L15: s5 = UINT64_C(0); goto L16;
L16: if (vv_p_4(&s4, &s5)) goto L17; goto L17;
L17:  goto L18;
L18:  goto L19;
L19: s6 = s6 * UINT64_C(33); goto L20;
L20: s6 = s6 + s5; goto L21;
L21: s10 = s10 + UINT64_C(1); goto L22;
L22: goto L12;
L23: if (vv_p_8(&s3, &s8)) goto L24; goto L24;
L24: s7 = s8.len; goto L25;
L25: s6 = s6 * UINT64_C(33); goto L26;
L26: (*a2) = s6 + s7; goto L27;
L27: vv_drop_3(&(s8)); goto L28;
L28: return true;
L29: vv_drop_1(&(s3)); goto L30;
L30: return false;
L31:  goto L32;
L32: vv_drop_3(&(s8)); goto L33;
L33: return false;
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

static inline bool vv_p_4(const vv_ref_2 *restrict a0, uint64_t *restrict a1) {
  goto L0;
L0: if (vv_p_5(&(*a1))) goto L1; goto L1;
L1: if (vv_p_6(&(*a0), &(*a1))) goto L2; goto L2;
L2: if (vv_p_7(&(*a1))) goto L3; goto L3;
L3: return true;
}

static inline bool vv_p_5(uint64_t *restrict a0) {
  goto L0;
L0: (*a0) = UINT64_C(14695981039346656037); goto L1;
L1: return true;
}

static inline bool vv_p_6(const vv_ref_2 *restrict a0, uint64_t *restrict a1) {
  uint64_t s2;
  goto L0;
L0: s2 = *(*a0); goto L1;
L1: (*a1) = (*a1) ^ s2; goto L2;
L2: (*a1) = (*a1) * UINT64_C(1099511628211); goto L3;
L3: return true;
}

static inline bool vv_p_7(uint64_t *restrict a0) {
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

static inline bool vv_p_8(vv_compact *restrict a0, vv_buffer *restrict a1) {
  uint64_t s2;
  goto L0;
L0: if (!((*a0).kept == (*a0).read || (*a0).read == (*a0).storage.len)) goto L1; (*a1) = (*a0).storage; (*a1).len -= (*a0).read - (*a0).kept; goto L4;
L1: if (!((*a0).read < (*a0).storage.len)) goto L3; s2 = ((uint64_t *)(*a0).storage.data)[(*a0).read++]; goto L2;
L2: ((uint64_t *)(*a0).storage.data)[(*a0).kept++] = s2; goto L1;
L3: (*a1) = (*a0).storage; (*a1).len = (*a0).kept; goto L4;
L4: return true;
}

bool vive_iter_words(uint64_t x0, uint64_t x1, uint64_t *result) {
  uint64_t x2;
  if (!vv_p_0(&x0, &x1, &x2)) return false;
  *result = x2;
  return true;
}

