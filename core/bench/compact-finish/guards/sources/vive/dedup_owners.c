#include "values.h"
#include <string.h>

typedef const vv_owner *vv_ref_4;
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
static inline bool vv_p_1(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2);
static inline bool vv_p_2(vv_buffer *restrict a0);
static inline bool vv_p_3(const vv_ref_4 *restrict a0, const vv_ref_4 *restrict a1, uint64_t *restrict a2);
static inline bool vv_p_4(vv_compact *restrict a0, vv_buffer *restrict a1);

static inline bool vv_p_0(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2) {
  vv_buffer s3;
  vv_owner s4;
  uint64_t s5;
  uint64_t s6;
  uint64_t s7;
  uint64_t s8;
  goto L0;
L0: if (vv_buffer_init(&s3, (*a0), sizeof(vv_owner))) goto L1; goto L26;
L1: s5 = UINT64_C(0); goto L2;
L2: if (s5 < (*a0)) goto L3; goto L10;
L3: if (vv_p_1(&s5, &(*a1), &s6)) goto L4; goto L25;
L4: s7 = s6 ^ UINT64_C(90); goto L5;
L5: if (vv_owner_from(&s4, (const uint64_t[]){s6, s7}, 2)) goto L6; goto L25;
L6:  goto L7;
L7: if (!(s3.len < s3.cap)) goto L24; ((vv_owner *)s3.data)[s3.len++] = s4; goto L8;
L8: s5 = s5 + UINT64_C(1); goto L9;
L9: goto L2;
L10: if (vv_p_2(&s3)) goto L11; goto L25;
L11: s8 = s3.len; goto L12;
L12: if (!(s3.len != 0)) goto L21; s4 = ((vv_owner *)s3.data)[--s3.len]; goto L13;
L13: if (!(UINT64_C(0) < s4.len)) goto L24; s6 = s4.data[UINT64_C(0)]; goto L14;
L14: if (!(UINT64_C(1) < s4.len)) goto L24; s7 = s4.data[UINT64_C(1)]; goto L15;
L15: s8 = s8 * UINT64_C(33); goto L16;
L16: s8 = s8 + s6; goto L17;
L17: s8 = s8 * UINT64_C(33); goto L18;
L18: s8 = s8 + s7; goto L19;
L19: vv_owner_drop(&(s4)); goto L20;
L20: goto L12;
L21: (*a2) = s8; goto L22;
L22: vv_drop_2(&(s3)); goto L23;
L23: return true;
L24: vv_owner_drop(&(s4)); goto L25;
L25: vv_drop_2(&(s3)); goto L26;
L26: return false;
}

static inline bool vv_p_1(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2) {
  goto L0;
L0: if ((*a1) == UINT64_C(0)) goto L1; goto L3;
L1: (*a2) = (*a0); goto L2;
L2: return true;
L3: if ((*a1) == UINT64_C(1)) goto L4; goto L6;
L4: (*a2) = (*a0) >> (UINT64_C(3) & 63); goto L5;
L5: return true;
L6: if ((*a1) == UINT64_C(2)) goto L7; goto L9;
L7: (*a2) = UINT64_C(0); goto L8;
L8: return true;
L9: (*a2) = (*a0) & UINT64_C(1); goto L10;
L10: return true;
}

static inline bool vv_p_2(vv_buffer *restrict a0) {
  vv_compact s1;
  vv_owner s2;
  vv_owner s3;
  vv_ref_4 s4;
  vv_ref_4 s5;
  uint64_t s6;
  goto L0;
L0: s1 = (vv_compact){.storage = (*a0)}; goto L1;
L1: if (!(s1.read < s1.storage.len)) goto L17; s2 = ((vv_owner *)s1.storage.data)[s1.read++]; goto L2;
L2: s4 = &s2; goto L3;
L3: if (!(s1.read < s1.storage.len)) goto L15; s3 = ((vv_owner *)s1.storage.data)[s1.read++]; goto L4;
L4: s5 = &s3; goto L5;
L5: s6 = UINT64_C(1); goto L6;
L6: if (vv_p_3(&s4, &s5, &s6)) goto L7; goto L7;
L7:  goto L8;
L8: if (s6 == UINT64_C(0)) goto L11; goto L9;
L9: vv_owner_drop(&(s3)); goto L10;
L10: goto L3;
L11:  goto L12;
L12: if (!(s1.kept < s1.read)) goto L19; ((vv_owner *)s1.storage.data)[s1.kept++] = s2; goto L13;
L13: s2 = s3; goto L14;
L14: goto L2;
L15:  goto L16;
L16: if (!(s1.kept < s1.read)) goto L20; ((vv_owner *)s1.storage.data)[s1.kept++] = s2; goto L17;
L17: if (vv_p_4(&s1, &(*a0))) goto L18; goto L18;
L18: return true;
L19: vv_owner_drop(&(s3)); goto L20;
L20: vv_owner_drop(&(s2)); goto L21;
L21: if (vv_p_4(&s1, &(*a0))) goto L22; goto L22;
L22: return false;
}

static inline bool vv_p_3(const vv_ref_4 *restrict a0, const vv_ref_4 *restrict a1, uint64_t *restrict a2) {
  uint64_t s3;
  uint64_t s4;
  uint64_t s5;
  uint64_t s6;
  uint64_t s7;
  goto L0;
L0: s3 = (*(*a0)).len; goto L1;
L1: s4 = (*(*a1)).len; goto L2;
L2: if (s3 == s4) goto L3; goto L12;
L3: s5 = UINT64_C(0); goto L4;
L4: if (s5 < s3) goto L5; goto L10;
L5: s6 = (*(*a0)).data[s5]; goto L6;
L6: if (!(s5 < (*(*a1)).len)) goto L12; s7 = (*(*a1)).data[s5]; goto L7;
L7: if (s6 == s7) goto L8; goto L12;
L8: s5 = s5 + UINT64_C(1); goto L9;
L9: goto L4;
L10: (*a2) = UINT64_C(1); goto L11;
L11: return true;
L12: (*a2) = UINT64_C(0); goto L13;
L13: return true;
}

static inline bool vv_p_4(vv_compact *restrict a0, vv_buffer *restrict a1) {
  vv_owner s2;
  goto L0;
L0: if (!((*a0).kept == (*a0).read || (*a0).read == (*a0).storage.len)) goto L1; (*a1) = (*a0).storage; (*a1).len -= (*a0).read - (*a0).kept; goto L3;
L1: if (!((*a0).read < (*a0).storage.len)) goto L0; s2 = ((vv_owner *)(*a0).storage.data)[(*a0).read++]; goto L2;
L2: if (!((*a0).kept < (*a0).read)) goto L2; ((vv_owner *)(*a0).storage.data)[(*a0).kept++] = s2; goto L1;
L3: return true;
}

bool vive_dedup_owners(uint64_t x0, uint64_t x1, uint64_t *result) {
  uint64_t x2;
  if (!vv_p_0(&x0, &x1, &x2)) return false;
  *result = x2;
  return true;
}

