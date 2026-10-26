#include "values.h"
#include <string.h>

typedef struct {
  vv_slots f0;
  uint64_t f1;
} vv_type_2;
static inline void vv_drop_1(vv_slots *p) {
  vv_slots_free(p);
}
static inline void vv_drop_2(vv_type_2 *p) {
  vv_drop_1(&(p->f0));
}

static inline bool vv_p_0(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2);
static inline bool vv_p_1(vv_type_2 *restrict a0, uint64_t *restrict a1);
static inline bool vv_p_2(vv_type_2 *restrict a0, uint64_t *restrict a1);
static inline bool vv_p_3(vv_type_2 *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2);
static inline bool vv_p_4(vv_slots *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2);
static inline bool vv_p_5(vv_type_2 *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2);
static inline bool vv_p_6(vv_type_2 *restrict a0, uint64_t *restrict a1);
static inline bool vv_p_7(vv_type_2 *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2);
static inline bool vv_p_8(vv_type_2 *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2);
static inline bool vv_p_9(vv_type_2 *restrict a0, uint64_t *restrict a1);

static inline bool vv_p_0(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2) {
  vv_type_2 s3;
  uint64_t s4;
  uint64_t s5;
  goto L0;
L0: if (vv_p_1(&s3, &(*a0))) goto L1; goto L22;
L1: s4 = UINT64_C(0); goto L2;
L2: if (s4 < (*a0)) goto L3; goto L7;
L3: s5 = s4; goto L4;
L4: if (vv_p_2(&s3, &s5)) goto L5; goto L20;
L5: s4 = s4 + UINT64_C(1); goto L6;
L6: goto L2;
L7: if (vv_p_5(&s3, &(*a0), &(*a1))) goto L8; goto L21;
L8: s5 = (*a0); goto L9;
L9: if (vv_p_2(&s3, &s5)) goto L10; goto L20;
L10: (*a2) = UINT64_C(0); goto L11;
L11: s4 = UINT64_C(0); goto L12;
L12: if (vv_p_8(&s3, &s4, &s5)) goto L13; goto L18;
L13: (*a2) = (*a2) * UINT64_C(33); goto L14;
L14: (*a2) = (*a2) + s5; goto L15;
L15:  goto L16;
L16: s4 = s4 + UINT64_C(1); goto L17;
L17: goto L12;
L18: vv_drop_2(&(s3)); goto L19;
L19: return true;
L20:  goto L21;
L21: vv_drop_2(&(s3)); goto L22;
L22: return false;
}

static inline bool vv_p_1(vv_type_2 *restrict a0, uint64_t *restrict a1) {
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
L8: if (vv_slots_init(&s2, s4, sizeof(uint64_t))) goto L9; goto L11;
L9: (*a0).f0 = s2; (*a0).f1 = s3; goto L10;
L10: return true;
L11: return false;
}

static inline bool vv_p_2(vv_type_2 *restrict a0, uint64_t *restrict a1) {
  uint64_t s2;
  goto L0;
L0: s2 = UINT64_C(0); goto L1;
L1: if (vv_p_3(&(*a0), &(*a1), &s2)) goto L2; goto L3;
L2: return true;
L3: return false;
}

static inline bool vv_p_3(vv_type_2 *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2) {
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
L9: if (!(vv_slots_vacant(&s3, s8))) goto L17; ((uint64_t *)s3.data)[s8] = (*a1); vv_slots_occupy(&s3, s8); goto L10;
L10: s4 = s8; goto L11;
L11: goto L15;
L12: s8 = s4 + s5; goto L13;
L13: s8 = s8 & s7; goto L14;
L14: if (!(vv_slots_vacant(&s3, s8))) goto L17; ((uint64_t *)s3.data)[s8] = (*a1); vv_slots_occupy(&s3, s8); goto L15;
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
L5: if (vv_slots_reserve(&(*a0), s3, sizeof(uint64_t))) goto L6; goto L22;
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
L17: if (!(vv_slots_has(&(*a0), s4) && vv_slots_vacant(&(*a0), s6))) goto L18; ((uint64_t *)(*a0).data)[s6] = ((uint64_t *)(*a0).data)[s4]; vv_slots_occupy(&(*a0), s6); vv_slots_vacate(&(*a0), s4); goto L18;
L18: s4 = s4 + UINT64_C(1); goto L19;
L19: goto L15;
L20: (*a2) = s3; goto L21;
L21: return true;
L22: return false;
}

static inline bool vv_p_5(vv_type_2 *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2) {
  uint64_t s3;
  uint64_t s4;
  goto L0;
L0: s3 = (*a1) >> (UINT64_C(2) & 63); goto L1;
L1: s3 = s3 * (*a2); goto L2;
L2: if (s3 == UINT64_C(0)) goto L7; goto L3;
L3: if (vv_p_6(&(*a0), &s4)) goto L4; goto L9;
L4: if (vv_p_2(&(*a0), &s4)) goto L5; goto L8;
L5: s3 = s3 - UINT64_C(1); goto L6;
L6: goto L2;
L7: return true;
L8:  goto L9;
L9: return false;
}

static inline bool vv_p_6(vv_type_2 *restrict a0, uint64_t *restrict a1) {
  uint64_t s2;
  goto L0;
L0: s2 = UINT64_C(1); goto L1;
L1: if (vv_p_7(&(*a0), &(*a1), &s2)) goto L2; goto L3;
L2: return true;
L3: return false;
}

static inline bool vv_p_7(vv_type_2 *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2) {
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
L6: if (!(vv_slots_has(&s3, s4))) goto L16; (*a1) = ((uint64_t *)s3.data)[s4]; vv_slots_vacate(&s3, s4); goto L7;
L7: s4 = s4 + UINT64_C(1); goto L8;
L8: s4 = s4 & s7; goto L9;
L9: goto L14;
L10: s5 = s5 - UINT64_C(1); goto L11;
L11: s8 = s4 + s5; goto L12;
L12: s8 = s8 & s7; goto L13;
L13: if (!(vv_slots_has(&s3, s8))) goto L16; (*a1) = ((uint64_t *)s3.data)[s8]; vv_slots_vacate(&s3, s8); goto L14;
L14: (*a0).f0 = s3; (*a0).f1 = s4; goto L15;
L15: return true;
L16: (*a0).f0 = s3; (*a0).f1 = s4; goto L17;
L17: return false;
}

static inline bool vv_p_8(vv_type_2 *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2) {
  uint64_t s3;
  goto L0;
L0: s3 = (*a1) & UINT64_C(1); goto L1;
L1: if (s3 == UINT64_C(0)) goto L2; goto L4;
L2: if (vv_p_6(&(*a0), &(*a2))) goto L3; goto L6;
L3: return true;
L4: if (vv_p_9(&(*a0), &(*a2))) goto L5; goto L6;
L5: return true;
L6: return false;
}

static inline bool vv_p_9(vv_type_2 *restrict a0, uint64_t *restrict a1) {
  uint64_t s2;
  goto L0;
L0: s2 = UINT64_C(0); goto L1;
L1: if (vv_p_7(&(*a0), &(*a1), &s2)) goto L2; goto L3;
L2: return true;
L3: return false;
}

bool vive_wrap_words(uint64_t x0, uint64_t x1, uint64_t *result) {
  uint64_t x2;
  if (!vv_p_0(&x0, &x1, &x2)) return false;
  *result = x2;
  return true;
}

