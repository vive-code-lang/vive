#include "values.h"
#include <string.h>

static inline void vv_drop_2(vv_buffer *p) {
  while (p->len) { vv_owner_drop(&(((vv_owner *)(*p).data)[--p->len])); }
  vv_buffer_free(p);
}
static inline void vv_drop_3(vv_compact *p) {
  for (size_t i = p->storage.len; i-- > p->read;) { vv_owner_drop(&(((vv_owner *)p->storage.data)[i])); }
  for (size_t i = p->kept; i-- > 0;) { vv_owner_drop(&(((vv_owner *)p->storage.data)[i])); }
  vv_buffer_free(&p->storage);
}

static inline bool vv_p_0(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2);
static inline bool vv_p_1(vv_buffer *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2);
static inline bool vv_p_2(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2);
static inline bool vv_p_3(vv_compact *restrict a0, vv_buffer *restrict a1);

static inline bool vv_p_0(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2) {
  vv_buffer s3;
  vv_owner s4;
  uint64_t s5;
  uint64_t s6;
  uint64_t s7;
  uint64_t s8;
  goto L0;
L0: if (vv_buffer_init(&s3, (*a0), sizeof(vv_owner))) goto L1; goto L24;
L1: s5 = UINT64_C(0); goto L2;
L2: if (s5 < (*a0)) goto L3; goto L8;
L3: s7 = s5 ^ UINT64_C(90); goto L4;
L4: if (vv_owner_from(&s4, (const uint64_t[]){s5, s7}, 2)) goto L5; goto L23;
L5: if (!(s3.len < s3.cap)) goto L22; ((vv_owner *)s3.data)[s3.len++] = s4; goto L6;
L6: s5 = s5 + UINT64_C(1); goto L7;
L7: goto L2;
L8: if (vv_p_1(&s3, &(*a0), &(*a1))) goto L9; goto L23;
L9: s8 = s3.len; goto L10;
L10: if (!(s3.len != 0)) goto L19; s4 = ((vv_owner *)s3.data)[--s3.len]; goto L11;
L11: if (!(UINT64_C(0) < s4.len)) goto L22; s6 = s4.data[UINT64_C(0)]; goto L12;
L12: if (!(UINT64_C(1) < s4.len)) goto L22; s7 = s4.data[UINT64_C(1)]; goto L13;
L13: s8 = s8 * UINT64_C(33); goto L14;
L14: s8 = s8 + s6; goto L15;
L15: s8 = s8 * UINT64_C(33); goto L16;
L16: s8 = s8 + s7; goto L17;
L17: vv_owner_drop(&(s4)); goto L18;
L18: goto L10;
L19: (*a2) = s8; goto L20;
L20: vv_drop_2(&(s3)); goto L21;
L21: return true;
L22: vv_owner_drop(&(s4)); goto L23;
L23: vv_drop_2(&(s3)); goto L24;
L24: return false;
}

static inline bool vv_p_1(vv_buffer *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2) {
  vv_compact s3;
  vv_owner s4;
  uint64_t s5;
  goto L0;
L0: if (vv_p_2(&(*a1), &(*a2), &s5)) goto L1; goto L9;
L1: s3 = (vv_compact){.storage = (*a0)}; goto L2;
L2: if (s5 == UINT64_C(0)) goto L7; goto L3;
L3: if (!(s3.read < s3.storage.len)) goto L7; s4 = ((vv_owner *)s3.storage.data)[s3.read++]; goto L4;
L4: vv_owner_drop(&(s4)); goto L5;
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
  vv_owner s2;
  goto L0;
L0: if (!((*a0).kept == (*a0).read || (*a0).read == (*a0).storage.len)) goto L1; (*a1) = (*a0).storage; (*a1).len -= (*a0).read - (*a0).kept; goto L3;
L1: if (!((*a0).read < (*a0).storage.len)) goto L0; s2 = ((vv_owner *)(*a0).storage.data)[(*a0).read++]; goto L2;
L2: if (!((*a0).kept < (*a0).read)) goto L2; ((vv_owner *)(*a0).storage.data)[(*a0).kept++] = s2; goto L1;
L3: return true;
}

bool vive_finish_owners(uint64_t x0, uint64_t x1, uint64_t *result) {
  uint64_t x2;
  if (!vv_p_0(&x0, &x1, &x2)) return false;
  *result = x2;
  return true;
}

