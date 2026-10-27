#include "values.h"
#include <string.h>

typedef struct {
  vv_slots f0;
  uint64_t f1;
} vv_type_3;
typedef struct {
  vv_type_3 f0;
} vv_type_4;
typedef const vv_owner *vv_ref_5;
static inline void vv_drop_2(vv_slots *p) {
  for (size_t i = p->cap; i-- > 0;) if (p->used[i]) { vv_owner_drop(&(((vv_owner *)(*p).data)[i])); }
  vv_slots_free(p);
}
static inline void vv_drop_3(vv_type_3 *p) {
  vv_drop_2(&(p->f0));
}
static inline void vv_drop_4(vv_type_4 *p) {
  vv_drop_3(&(p->f0));
}

static inline bool vv_p_0(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2);
static inline bool vv_p_1(vv_type_3 *restrict a0, uint64_t *restrict a1);
static inline bool vv_p_2(vv_type_3 *restrict a0, vv_owner *restrict a1);
static inline bool vv_p_3(vv_type_3 *restrict a0, vv_owner *restrict a1, uint64_t *restrict a2);
static inline bool vv_p_4(vv_slots *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2);
static inline bool vv_p_5(vv_type_3 *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3);
static inline bool vv_p_6(vv_type_3 *restrict a0, vv_owner *restrict a1);
static inline bool vv_p_7(vv_type_3 *restrict a0, vv_owner *restrict a1, uint64_t *restrict a2);
static inline bool vv_p_8(vv_type_3 *restrict a0, vv_type_4 *restrict a1);
static inline bool vv_p_9(vv_type_4 *restrict a0, vv_owner *restrict a1);
static inline bool vv_p_10(vv_type_4 *restrict a0, vv_owner *restrict a1);
static inline bool vv_p_11(vv_type_3 *restrict a0, vv_owner *restrict a1);
static inline bool vv_p_12(vv_owner *restrict a0, uint64_t *restrict a1);
static inline bool vv_p_13(const vv_ref_5 *restrict a0, uint64_t *restrict a1);
static inline bool vv_p_14(uint64_t *restrict a0);
static inline bool vv_p_15(const vv_ref_5 *restrict a0, uint64_t *restrict a1);
static inline bool vv_p_16(uint64_t *restrict a0);
static inline bool vv_p_17(vv_type_4 *restrict a0, uint64_t *restrict a1);
static inline bool vv_p_18(vv_type_3 *restrict a0, uint64_t *restrict a1);
static inline bool vv_p_19(vv_type_4 *restrict a0, vv_type_3 *restrict a1);
static inline bool vv_p_20(vv_type_3 *restrict a0);

static inline bool vv_p_0(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2) {
  vv_type_3 s3;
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
L10: if (vv_p_5(&s3, &(*a0), &(*a1), &(*a2))) goto L11; goto L14;
L11: return true;
L12: vv_owner_drop(&(s4)); goto L13;
L13: vv_drop_3(&(s3)); goto L14;
L14: return false;
}

static inline bool vv_p_1(vv_type_3 *restrict a0, uint64_t *restrict a1) {
  vv_slots s2;
  uint64_t s3;
  uint64_t s4;
  goto L0;
L0: s3 = UINT64_C(0); goto L1;
L1: s4 = UINT64_C(0); goto L2;
L2: if ((*a1) == UINT64_C(0)) goto L8; goto L3;
L3: s4 = UINT64_C(1); goto L4;
L4: if ((*a1) <= s4) goto L8; goto L5;
L5: if (s4 <= UINT64_C(9223372036854775807)) goto L6; goto L11;
L6: s4 = s4 + s4; goto L7;
L7: goto L4;
L8: if (vv_slots_init(&s2, s4, sizeof(vv_owner))) goto L9; goto L11;
L9: (*a0).f0 = s2; (*a0).f1 = s3; goto L10;
L10: return true;
L11: return false;
}

static inline bool vv_p_2(vv_type_3 *restrict a0, vv_owner *restrict a1) {
  uint64_t s2;
  goto L0;
L0: s2 = UINT64_C(0); goto L1;
L1: if (vv_p_3(&(*a0), &(*a1), &s2)) goto L2; goto L3;
L2: return true;
L3: return false;
}

static inline bool vv_p_3(vv_type_3 *restrict a0, vv_owner *restrict a1, uint64_t *restrict a2) {
  vv_slots s3;
  uint64_t s4;
  uint64_t s5;
  uint64_t s6;
  uint64_t s7;
  uint64_t s8;
  goto L0;
L0: s3 = (*a0).f0; s4 = (*a0).f1; goto L1;
L1: s5 = s3.len; goto L2;
L2: s6 = s3.cap; goto L3;
L3: if (s5 < s6) goto L5; goto L4;
L4: if (vv_p_4(&s3, &s4, &s6)) goto L5; goto L17;
L5: s7 = s6 - UINT64_C(1); goto L6;
L6: if ((*a2) == UINT64_C(0)) goto L12; goto L7;
L7: s8 = s4 - UINT64_C(1); goto L8;
L8: s8 = s8 & s7; goto L9;
L9: if (!(vv_slots_vacant(&s3, s8))) goto L17; ((vv_owner *)s3.data)[s8] = (*a1); vv_slots_occupy(&s3, s8); goto L10;
L10: s4 = s8; goto L11;
L11: goto L15;
L12: s8 = s4 + s5; goto L13;
L13: s8 = s8 & s7; goto L14;
L14: if (!(vv_slots_vacant(&s3, s8))) goto L17; ((vv_owner *)s3.data)[s8] = (*a1); vv_slots_occupy(&s3, s8); goto L15;
L15: (*a0).f0 = s3; (*a0).f1 = s4; goto L16;
L16: return true;
L17: (*a0).f0 = s3; (*a0).f1 = s4; goto L18;
L18: return false;
}

static inline bool vv_p_4(vv_slots *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2) {
  uint64_t s3;
  uint64_t s4;
  uint64_t s5;
  uint64_t s6;
  uint64_t s7;
  goto L0;
L0: if ((*a2) == UINT64_C(0)) goto L1; goto L3;
L1: s3 = UINT64_C(4); goto L2;
L2: goto L5;
L3: if ((*a2) <= UINT64_C(9223372036854775807)) goto L4; goto L22;
L4: s3 = (*a2) + (*a2); goto L5;
L5: if (vv_slots_reserve(&(*a0), s3, sizeof(vv_owner))) goto L6; goto L22;
L6: if ((*a1) == UINT64_C(0)) goto L20; goto L7;
L7: s7 = (*a2) - (*a1); goto L8;
L8: if ((*a1) <= s7) goto L9; goto L12;
L9: s4 = UINT64_C(0); goto L10;
L10: s5 = (*a1); goto L11;
L11: goto L15;
L12: s4 = (*a1); goto L13;
L13: s5 = (*a2); goto L14;
L14: (*a1) = (*a1) + (*a2); goto L15;
L15: if (s4 < s5) goto L16; goto L20;
L16: s6 = s4 + (*a2); goto L17;
L17: if (!(vv_slots_has(&(*a0), s4) && vv_slots_vacant(&(*a0), s6))) goto L18; ((vv_owner *)(*a0).data)[s6] = ((vv_owner *)(*a0).data)[s4]; vv_slots_occupy(&(*a0), s6); vv_slots_vacate(&(*a0), s4); goto L18;
L18: s4 = s4 + UINT64_C(1); goto L19;
L19: goto L15;
L20: (*a2) = s3; goto L21;
L21: return true;
L22: return false;
}

static inline bool vv_p_5(vv_type_3 *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3) {
  vv_type_4 s4;
  vv_owner s5;
  uint64_t s6;
  uint64_t s7;
  uint64_t s8;
  uint64_t s9;
  uint64_t s10;
  goto L0;
L0: if ((*a2) == UINT64_C(0)) goto L7; goto L1;
L1: s7 = (*a1) >> (UINT64_C(2) & 63); goto L2;
L2: if (s7 == UINT64_C(0)) goto L7; goto L3;
L3: if (vv_p_6(&(*a0), &s5)) goto L4; goto L36;
L4: if (vv_p_2(&(*a0), &s5)) goto L5; goto L35;
L5: s7 = s7 - UINT64_C(1); goto L6;
L6: goto L2;
L7: if (vv_p_8(&(*a0), &s4)) goto L8; goto L36;
L8: s10 = UINT64_C(7); goto L9;
L9: s6 = UINT64_C(0); goto L10;
L10: s7 = (*a1); goto L11;
L11: if ((*a2) < UINT64_C(4)) goto L13; goto L12;
L12: s7 = (*a1) >> (UINT64_C(2) & 63); goto L13;
L13: if (s6 < s7) goto L14; goto L23;
L14: if ((*a2) == UINT64_C(2)) goto L18; goto L15;
L15: if ((*a2) == UINT64_C(3)) goto L19; goto L16;
L16: s8 = s6 & UINT64_C(1); goto L17;
L17: if (s8 == UINT64_C(0)) goto L18; goto L19;
L18: if (vv_p_9(&s4, &s5)) goto L20; goto L38;
L19: if (vv_p_10(&s4, &s5)) goto L20; goto L38;
L20: if (vv_p_12(&s5, &s10)) goto L21; goto L21;
L21: s6 = s6 + UINT64_C(1); goto L22;
L22: goto L13;
L23: if (vv_p_17(&s4, &s9)) goto L24; goto L38;
L24: s10 = s10 * UINT64_C(33); goto L25;
L25: s10 = s10 + s9; goto L26;
L26: if ((*a2) == UINT64_C(5)) goto L29; goto L27;
L27: vv_drop_4(&(s4)); goto L28;
L28: goto L33;
L29: if (vv_p_19(&s4, &(*a0))) goto L30; goto L30;
L30: if (vv_p_11(&(*a0), &s5)) goto L31; goto L32;
L31: if (vv_p_12(&s5, &s10)) goto L30; goto L30;
L32: if (vv_p_20(&(*a0))) goto L33; goto L36;
L33: (*a3) = s10; goto L34;
L34: return true;
L35: vv_owner_drop(&(s5)); goto L36;
L36: vv_drop_3(&((*a0))); goto L37;
L37: return false;
L38: vv_drop_4(&(s4)); goto L39;
L39: return false;
}

static inline bool vv_p_6(vv_type_3 *restrict a0, vv_owner *restrict a1) {
  uint64_t s2;
  goto L0;
L0: s2 = UINT64_C(1); goto L1;
L1: if (vv_p_7(&(*a0), &(*a1), &s2)) goto L2; goto L3;
L2: return true;
L3: return false;
}

static inline bool vv_p_7(vv_type_3 *restrict a0, vv_owner *restrict a1, uint64_t *restrict a2) {
  vv_slots s3;
  uint64_t s4;
  uint64_t s5;
  uint64_t s6;
  uint64_t s7;
  uint64_t s8;
  goto L0;
L0: s3 = (*a0).f0; s4 = (*a0).f1; goto L1;
L1: s5 = s3.len; goto L2;
L2: if (s5 == UINT64_C(0)) goto L16; goto L3;
L3: s6 = s3.cap; goto L4;
L4: s7 = s6 - UINT64_C(1); goto L5;
L5: if ((*a2) == UINT64_C(0)) goto L10; goto L6;
L6: if (!(vv_slots_has(&s3, s4))) goto L16; (*a1) = ((vv_owner *)s3.data)[s4]; vv_slots_vacate(&s3, s4); goto L7;
L7: s4 = s4 + UINT64_C(1); goto L8;
L8: s4 = s4 & s7; goto L9;
L9: goto L14;
L10: s5 = s5 - UINT64_C(1); goto L11;
L11: s8 = s4 + s5; goto L12;
L12: s8 = s8 & s7; goto L13;
L13: if (!(vv_slots_has(&s3, s8))) goto L16; (*a1) = ((vv_owner *)s3.data)[s8]; vv_slots_vacate(&s3, s8); goto L14;
L14: (*a0).f0 = s3; (*a0).f1 = s4; goto L15;
L15: return true;
L16: (*a0).f0 = s3; (*a0).f1 = s4; goto L17;
L17: return false;
}

static inline bool vv_p_8(vv_type_3 *restrict a0, vv_type_4 *restrict a1) {
  goto L0;
L0: (*a1).f0 = (*a0); goto L1;
L1: return true;
}

static inline bool vv_p_9(vv_type_4 *restrict a0, vv_owner *restrict a1) {
  vv_type_3 s2;
  goto L0;
L0: s2 = (*a0).f0; goto L1;
L1: if (vv_p_6(&s2, &(*a1))) goto L2; goto L4;
L2: (*a0).f0 = s2; goto L3;
L3: return true;
L4: (*a0).f0 = s2; goto L5;
L5: return false;
}

static inline bool vv_p_10(vv_type_4 *restrict a0, vv_owner *restrict a1) {
  vv_type_3 s2;
  goto L0;
L0: s2 = (*a0).f0; goto L1;
L1: if (vv_p_11(&s2, &(*a1))) goto L2; goto L4;
L2: (*a0).f0 = s2; goto L3;
L3: return true;
L4: (*a0).f0 = s2; goto L5;
L5: return false;
}

static inline bool vv_p_11(vv_type_3 *restrict a0, vv_owner *restrict a1) {
  uint64_t s2;
  goto L0;
L0: s2 = UINT64_C(0); goto L1;
L1: if (vv_p_7(&(*a0), &(*a1), &s2)) goto L2; goto L3;
L2: return true;
L3: return false;
}

static inline bool vv_p_12(vv_owner *restrict a0, uint64_t *restrict a1) {
  vv_ref_5 s2;
  uint64_t s3;
  goto L0;
L0: s2 = &(*a0); goto L1;
L1: s3 = UINT64_C(0); goto L2;
L2: if (vv_p_13(&s2, &s3)) goto L3; goto L3;
L3:  goto L4;
L4: vv_owner_drop(&((*a0))); goto L5;
L5: (*a1) = (*a1) * UINT64_C(33); goto L6;
L6: (*a1) = (*a1) + s3; goto L7;
L7: return true;
}

static inline bool vv_p_13(const vv_ref_5 *restrict a0, uint64_t *restrict a1) {
  goto L0;
L0: if (vv_p_14(&(*a1))) goto L1; goto L1;
L1: if (vv_p_15(&(*a0), &(*a1))) goto L2; goto L2;
L2: if (vv_p_16(&(*a1))) goto L3; goto L3;
L3: return true;
}

static inline bool vv_p_14(uint64_t *restrict a0) {
  goto L0;
L0: (*a0) = UINT64_C(14695981039346656037); goto L1;
L1: return true;
}

static inline bool vv_p_15(const vv_ref_5 *restrict a0, uint64_t *restrict a1) {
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

static inline bool vv_p_16(uint64_t *restrict a0) {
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

static inline bool vv_p_17(vv_type_4 *restrict a0, uint64_t *restrict a1) {
  vv_type_3 s2;
  goto L0;
L0: s2 = (*a0).f0; goto L1;
L1: if (vv_p_18(&s2, &(*a1))) goto L2; goto L4;
L2: (*a0).f0 = s2; goto L3;
L3: return true;
L4: (*a0).f0 = s2; goto L5;
L5: return false;
}

static inline bool vv_p_18(vv_type_3 *restrict a0, uint64_t *restrict a1) {
  vv_slots s2;
  uint64_t s3;
  goto L0;
L0: s2 = (*a0).f0; s3 = (*a0).f1; goto L1;
L1: (*a1) = s2.len; goto L2;
L2: (*a0).f0 = s2; (*a0).f1 = s3; goto L3;
L3: return true;
}

static inline bool vv_p_19(vv_type_4 *restrict a0, vv_type_3 *restrict a1) {
  goto L0;
L0: (*a1) = (*a0).f0; goto L1;
L1: return true;
}

static inline bool vv_p_20(vv_type_3 *restrict a0) {
  vv_slots s1;
  uint64_t s2;
  goto L0;
L0: s1 = (*a0).f0; s2 = (*a0).f1; goto L1;
L1: if (!(s1.len == 0)) goto L3; vv_slots_free(&s1); goto L2;
L2: return true;
L3: (*a0).f0 = s1; (*a0).f1 = s2; goto L4;
L4: return false;
}

bool vive_ring_owners(uint64_t x0, uint64_t x1, uint64_t *result) {
  uint64_t x2;
  if (!vv_p_0(&x0, &x1, &x2)) return false;
  *result = x2;
  return true;
}

