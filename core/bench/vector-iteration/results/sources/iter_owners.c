#include "values.h"
#include <string.h>

typedef struct {
  vv_compact f0;
  uint64_t f1;
} vv_type_4;
typedef const vv_owner *vv_ref_5;
static inline void vv_drop_2(vv_buffer *p) {
  while (p->len) { vv_owner_drop(&(((vv_owner *)(*p).data)[--p->len])); }
  vv_buffer_free(p);
}
static inline void vv_drop_3(vv_compact *p) {
  for (size_t i = p->storage.len; i-- > p->read;) { vv_owner_drop(&(((vv_owner *)p->storage.data)[i])); }
  for (size_t i = p->kept; i-- > 0;) { vv_owner_drop(&(((vv_owner *)p->storage.data)[i])); }
  vv_buffer_free(&p->storage);
}
static inline void vv_drop_4(vv_type_4 *p) {
  vv_drop_3(&(p->f0));
}

static inline bool vv_p_0(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2);
static inline bool vv_p_1(vv_buffer *restrict a0, uint64_t *restrict a1);
static inline bool vv_p_2(vv_buffer *restrict a0, vv_owner *restrict a1);
static inline bool vv_p_3(vv_buffer *restrict a0);
static inline bool vv_p_4(vv_buffer *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3);
static inline bool vv_p_5(vv_buffer *restrict a0, vv_type_4 *restrict a1);
static inline bool vv_p_6(vv_type_4 *restrict a0, vv_owner *restrict a1);
static inline bool vv_p_7(vv_type_4 *restrict a0, vv_owner *restrict a1);
static inline bool vv_p_8(vv_owner *restrict a0, uint64_t *restrict a1);
static inline bool vv_p_9(const vv_ref_5 *restrict a0, uint64_t *restrict a1);
static inline bool vv_p_10(uint64_t *restrict a0);
static inline bool vv_p_11(const vv_ref_5 *restrict a0, uint64_t *restrict a1);
static inline bool vv_p_12(uint64_t *restrict a0);
static inline bool vv_p_13(vv_type_4 *restrict a0, uint64_t *restrict a1);
static inline bool vv_p_14(vv_type_4 *restrict a0, vv_buffer *restrict a1);
static inline bool vv_p_15(vv_compact *restrict a0, vv_buffer *restrict a1);
static inline bool vv_p_16(vv_buffer *restrict a0, vv_owner *restrict a1);
static inline bool vv_p_17(vv_buffer *restrict a0);

static inline bool vv_p_0(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2) {
  vv_buffer s3;
  vv_owner s4;
  uint64_t s5;
  uint64_t s6;
  uint64_t s7;
  goto L0;
L0: if (vv_p_1(&s3, &(*a0))) goto L1; goto L14;
L1: s5 = UINT64_C(0); goto L2;
L2: if (s5 < (*a0)) goto L3; goto L10;
L3: s6 = s5 * UINT64_C(2654435761); goto L4;
L4: s6 = s6 + UINT64_C(109); goto L5;
L5: s7 = s6 ^ UINT64_C(90); goto L6;
L6: if (vv_owner_from(&s4, (const uint64_t[]){s6, s7}, 2)) goto L7; goto L13;
L7: if (vv_p_2(&s3, &s4)) goto L8; goto L12;
L8: s5 = s5 + UINT64_C(1); goto L9;
L9: goto L2;
L10: if (vv_p_4(&s3, &(*a0), &(*a1), &(*a2))) goto L11; goto L14;
L11: return true;
L12: vv_owner_drop(&(s4)); goto L13;
L13: vv_drop_2(&(s3)); goto L14;
L14: return false;
}

static inline bool vv_p_1(vv_buffer *restrict a0, uint64_t *restrict a1) {
  goto L0;
L0: if (vv_buffer_init(&(*a0), (*a1), sizeof(vv_owner))) goto L1; goto L2;
L1: return true;
L2: return false;
}

static inline bool vv_p_2(vv_buffer *restrict a0, vv_owner *restrict a1) {
  goto L0;
L0: if (vv_p_3(&(*a0))) goto L1; goto L3;
L1: if (!((*a0).len < (*a0).cap)) goto L3; ((vv_owner *)(*a0).data)[(*a0).len++] = (*a1); goto L2;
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
L8: if (vv_buffer_reserve(&(*a0), s3, sizeof(vv_owner))) goto L9; goto L10;
L9: return true;
L10: return false;
}

static inline bool vv_p_4(vv_buffer *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3) {
  vv_type_4 s4;
  vv_owner s5;
  uint64_t s6;
  uint64_t s7;
  uint64_t s8;
  uint64_t s9;
  uint64_t s10;
  goto L0;
L0: if (vv_p_5(&(*a0), &s4)) goto L1; goto L30;
L1: s7 = UINT64_C(0); goto L2;
L2: s10 = UINT64_C(7); goto L3;
L3: s6 = (*a1); goto L4;
L4: if ((*a2) < UINT64_C(3)) goto L6; goto L5;
L5: s6 = (*a1) >> (UINT64_C(2) & 63); goto L6;
L6: if (s7 < s6) goto L7; goto L16;
L7: if ((*a2) == UINT64_C(0)) goto L11; goto L8;
L8: if ((*a2) == UINT64_C(1)) goto L12; goto L9;
L9: s8 = s7 & UINT64_C(1); goto L10;
L10: if (s8 == UINT64_C(0)) goto L11; goto L12;
L11: if (vv_p_6(&s4, &s5)) goto L13; goto L28;
L12: if (vv_p_7(&s4, &s5)) goto L13; goto L28;
L13: if (vv_p_8(&s5, &s10)) goto L14; goto L28;
L14: s7 = s7 + UINT64_C(1); goto L15;
L15: goto L6;
L16: if (vv_p_13(&s4, &s9)) goto L17; goto L28;
L17: s10 = s10 * UINT64_C(33); goto L18;
L18: s10 = s10 + s9; goto L19;
L19: if ((*a2) == UINT64_C(4)) goto L22; goto L20;
L20: vv_drop_4(&(s4)); goto L21;
L21: goto L26;
L22: if (vv_p_14(&s4, &(*a0))) goto L23; goto L23;
L23: if (vv_p_16(&(*a0), &s5)) goto L24; goto L25;
L24: if (vv_p_8(&s5, &s10)) goto L23; goto L30;
L25: if (vv_p_17(&(*a0))) goto L26; goto L30;
L26: (*a3) = s10; goto L27;
L27: return true;
L28: vv_drop_4(&(s4)); goto L29;
L29: return false;
L30: vv_drop_2(&((*a0))); goto L31;
L31: return false;
}

static inline bool vv_p_5(vv_buffer *restrict a0, vv_type_4 *restrict a1) {
  vv_compact s2;
  uint64_t s3;
  goto L0;
L0: s3 = (*a0).len; goto L1;
L1: s2 = (vv_compact){.storage = (*a0)}; goto L2;
L2: (*a1).f0 = s2; (*a1).f1 = s3; goto L3;
L3: return true;
}

static inline bool vv_p_6(vv_type_4 *restrict a0, vv_owner *restrict a1) {
  vv_compact s2;
  uint64_t s3;
  goto L0;
L0: s2 = (*a0).f0; s3 = (*a0).f1; goto L1;
L1: if (!(s2.read < s2.storage.len)) goto L5; (*a1) = ((vv_owner *)s2.storage.data)[s2.read++]; goto L2;
L2: s3 = s3 - UINT64_C(1); goto L3;
L3: (*a0).f0 = s2; (*a0).f1 = s3; goto L4;
L4: return true;
L5: (*a0).f0 = s2; (*a0).f1 = s3; goto L6;
L6: return false;
}

static inline bool vv_p_7(vv_type_4 *restrict a0, vv_owner *restrict a1) {
  vv_compact s2;
  uint64_t s3;
  goto L0;
L0: s2 = (*a0).f0; s3 = (*a0).f1; goto L1;
L1: if (!(s2.read < s2.storage.len)) goto L5; (*a1) = ((vv_owner *)s2.storage.data)[--s2.storage.len]; goto L2;
L2: s3 = s3 - UINT64_C(1); goto L3;
L3: (*a0).f0 = s2; (*a0).f1 = s3; goto L4;
L4: return true;
L5: (*a0).f0 = s2; (*a0).f1 = s3; goto L6;
L6: return false;
}

static inline bool vv_p_8(vv_owner *restrict a0, uint64_t *restrict a1) {
  vv_ref_5 s2;
  uint64_t s3;
  goto L0;
L0: s2 = &(*a0); goto L1;
L1: s3 = UINT64_C(0); goto L2;
L2: if (vv_p_9(&s2, &s3)) goto L3; goto L3;
L3:  goto L4;
L4: vv_owner_drop(&((*a0))); goto L5;
L5: (*a1) = (*a1) * UINT64_C(33); goto L6;
L6: (*a1) = (*a1) + s3; goto L7;
L7: return true;
}

static inline bool vv_p_9(const vv_ref_5 *restrict a0, uint64_t *restrict a1) {
  goto L0;
L0: if (vv_p_10(&(*a1))) goto L1; goto L1;
L1: if (vv_p_11(&(*a0), &(*a1))) goto L2; goto L2;
L2: if (vv_p_12(&(*a1))) goto L3; goto L3;
L3: return true;
}

static inline bool vv_p_10(uint64_t *restrict a0) {
  goto L0;
L0: (*a0) = UINT64_C(14695981039346656037); goto L1;
L1: return true;
}

static inline bool vv_p_11(const vv_ref_5 *restrict a0, uint64_t *restrict a1) {
  uint64_t s2;
  uint64_t s3;
  uint64_t s4;
  goto L0;
L0: s2 = (*(*a0)).len; goto L1;
L1: (*a1) = (*a1) ^ s2; goto L2;
L2: (*a1) = (*a1) * UINT64_C(1099511628211); goto L3;
L3: s3 = UINT64_C(0); goto L4;
L4: if (!(s3 < (*(*a0)).len)) goto L9; s4 = (*(*a0)).data[s3]; goto L5;
L5: (*a1) = (*a1) ^ s4; goto L6;
L6: (*a1) = (*a1) * UINT64_C(1099511628211); goto L7;
L7: s3 = s3 + UINT64_C(1); goto L8;
L8: goto L4;
L9: return true;
}

static inline bool vv_p_12(uint64_t *restrict a0) {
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

static inline bool vv_p_13(vv_type_4 *restrict a0, uint64_t *restrict a1) {
  vv_compact s2;
  uint64_t s3;
  goto L0;
L0: s2 = (*a0).f0; s3 = (*a0).f1; goto L1;
L1: (*a1) = s3; goto L2;
L2: (*a0).f0 = s2; (*a0).f1 = s3; goto L3;
L3: return true;
}

static inline bool vv_p_14(vv_type_4 *restrict a0, vv_buffer *restrict a1) {
  vv_compact s2;
  uint64_t s3;
  goto L0;
L0: s2 = (*a0).f0; s3 = (*a0).f1; goto L1;
L1: if (vv_p_15(&s2, &(*a1))) goto L2; goto L2;
L2: return true;
}

static inline bool vv_p_15(vv_compact *restrict a0, vv_buffer *restrict a1) {
  vv_owner s2;
  goto L0;
L0: if (!((*a0).kept == (*a0).read || (*a0).read == (*a0).storage.len)) goto L1; (*a1) = (*a0).storage; (*a1).len -= (*a0).read - (*a0).kept; goto L4;
L1: if (!((*a0).read < (*a0).storage.len)) goto L3; s2 = ((vv_owner *)(*a0).storage.data)[(*a0).read++]; goto L2;
L2: ((vv_owner *)(*a0).storage.data)[(*a0).kept++] = s2; goto L1;
L3: (*a1) = (*a0).storage; (*a1).len = (*a0).kept; goto L4;
L4: return true;
}

static inline bool vv_p_16(vv_buffer *restrict a0, vv_owner *restrict a1) {
  goto L0;
L0: if (!((*a0).len != 0)) goto L2; (*a1) = ((vv_owner *)(*a0).data)[--(*a0).len]; goto L1;
L1: return true;
L2: return false;
}

static inline bool vv_p_17(vv_buffer *restrict a0) {
  goto L0;
L0: if (!((*a0).len == 0)) goto L2; vv_buffer_free(&(*a0)); goto L1;
L1: return true;
L2: return false;
}

bool vive_iter_owners(uint64_t x0, uint64_t x1, uint64_t *result) {
  uint64_t x2;
  if (!vv_p_0(&x0, &x1, &x2)) return false;
  *result = x2;
  return true;
}

