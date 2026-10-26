#include "values.h"
#include <string.h>

static inline void vv_drop_1(vv_buffer *p) {
  vv_buffer_free(p);
}
static inline void vv_drop_2(vv_compact *p) {
  vv_buffer_free(&p->storage);
}

static inline bool vv_p_0(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2);
static inline bool vv_p_1(vv_buffer *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2);
static inline bool vv_p_2(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2);
static inline bool vv_p_3(vv_compact *restrict a0, vv_buffer *restrict a1);

static inline bool vv_p_0(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2) {
  vv_buffer s3;
  uint64_t s4;
  uint64_t s5;
  uint64_t s6;
  goto L0;
L0: if (vv_buffer_init(&s3, (*a0), sizeof(uint64_t))) goto L1; goto L18;
L1: s4 = UINT64_C(0); goto L2;
L2: if (s4 < (*a0)) goto L3; goto L7;
L3: s5 = s4; goto L4;
L4: if (!(s3.len < s3.cap)) goto L17; ((uint64_t *)s3.data)[s3.len++] = s5; goto L5;
L5: s4 = s4 + UINT64_C(1); goto L6;
L6: goto L2;
L7: if (vv_p_1(&s3, &(*a0), &(*a1))) goto L8; goto L17;
L8: s6 = s3.len; goto L9;
L9: if (!(s3.len != 0)) goto L14; s5 = ((uint64_t *)s3.data)[--s3.len]; goto L10;
L10: s6 = s6 * UINT64_C(33); goto L11;
L11: s6 = s6 + s5; goto L12;
L12:  goto L13;
L13: goto L9;
L14: (*a2) = s6; goto L15;
L15: vv_drop_1(&(s3)); goto L16;
L16: return true;
L17: vv_drop_1(&(s3)); goto L18;
L18: return false;
}

static inline bool vv_p_1(vv_buffer *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2) {
  vv_compact s3;
  uint64_t s4;
  uint64_t s5;
  goto L0;
L0: if (vv_p_2(&(*a1), &(*a2), &s5)) goto L1; goto L9;
L1: s3 = (vv_compact){.storage = (*a0)}; goto L2;
L2: if (s5 == UINT64_C(0)) goto L7; goto L3;
L3: if (!(s3.read < s3.storage.len)) goto L7; s4 = ((uint64_t *)s3.storage.data)[s3.read++]; goto L4;
L4:  goto L5;
L5: s5 = s5 - UINT64_C(1); goto L6;
L6: goto L2;
L7: if (vv_p_3(&s3, &(*a0))) goto L8; goto L9;
L8: return true;
L9: return false;
}

static inline bool vv_p_2(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2) {
  goto L0;
L0: if ((*a1) == UINT64_C(3)) goto L1; goto L3;
L1: (*a2) = (*a0); goto L2;
L2: return true;
L3: (*a2) = (*a0) >> (UINT64_C(2) & 63); goto L4;
L4: (*a2) = (*a2) * (*a1); goto L5;
L5: return true;
}

static inline bool vv_p_3(vv_compact *restrict a0, vv_buffer *restrict a1) {
  uint64_t s2;
  goto L0;
L0: if (!((*a0).kept == (*a0).read || (*a0).read == (*a0).storage.len)) goto L1; (*a1) = (*a0).storage; (*a1).len -= (*a0).read - (*a0).kept; goto L3;
L1: if (!((*a0).read < (*a0).storage.len)) goto L0; s2 = ((uint64_t *)(*a0).storage.data)[(*a0).read++]; goto L2;
L2: if (!((*a0).kept < (*a0).read)) goto L2; ((uint64_t *)(*a0).storage.data)[(*a0).kept++] = s2; goto L1;
L3: return true;
}

bool vive_finish_words(uint64_t x0, uint64_t x1, uint64_t *result) {
  uint64_t x2;
  if (!vv_p_0(&x0, &x1, &x2)) return false;
  *result = x2;
  return true;
}

