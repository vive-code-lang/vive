#include "values.h"
#include <string.h>

typedef struct {
  vv_slots f0;
  uint64_t f1;
} vv_type_3;
static inline void vv_drop_2(vv_slots *p) {
  for (size_t i = p->cap; i-- > 0;) if (p->used[i]) { vv_owner_drop(&(((vv_owner *)(*p).data)[i])); }
  vv_slots_free(p);
}
static inline void vv_drop_3(vv_type_3 *p) {
  vv_drop_2(&(p->f0));
}

static inline bool vv_p_0(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2);
static inline bool vv_p_1(vv_type_3 *restrict a0, uint64_t *restrict a1);
static inline bool vv_p_2(vv_type_3 *restrict a0, vv_owner *restrict a1);
static inline bool vv_p_3(vv_type_3 *restrict a0, vv_owner *restrict a1, uint64_t *restrict a2);
static inline bool vv_p_4(vv_slots *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2);
static inline bool vv_p_5(vv_type_3 *restrict a0, vv_owner *restrict a1);
static inline bool vv_p_6(vv_type_3 *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2);
static inline bool vv_p_7(vv_type_3 *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2);
static inline bool vv_p_8(vv_type_3 *restrict a0, uint64_t *restrict a1, vv_owner *restrict a2);
static inline bool vv_p_9(vv_type_3 *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2, vv_owner *restrict a3);
static inline bool vv_p_10(vv_type_3 *restrict a0, uint64_t *restrict a1, vv_owner *restrict a2);
static inline bool vv_p_11(vv_type_3 *restrict a0, vv_owner *restrict a1);
static inline bool vv_p_12(vv_type_3 *restrict a0, vv_owner *restrict a1, uint64_t *restrict a2);
static inline bool vv_p_13(vv_type_3 *restrict a0);

static inline bool vv_p_0(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2) {
  vv_type_3 s3;
  uint64_t s4;
  uint64_t s5;
  uint64_t s6;
  vv_owner s7;
  uint64_t s8;
  goto L0;
L0: if (vv_p_1(&s3, &(*a0))) goto L1; goto L25;
L1: s5 = (*a0) >> (UINT64_C(2) & 63); goto L2;
L2: s4 = UINT64_C(0); goto L3;
L3: if (s4 < (*a0)) goto L4; goto L12;
L4: s6 = s4 + UINT64_C(1); goto L5;
L5: s8 = s6 ^ UINT64_C(90); goto L6;
L6: if (vv_owner_from(&s7, (const uint64_t[]){s6, s8}, 2)) goto L7; goto L24;
L7: if (s4 < s5) goto L8; goto L9;
L8: if (vv_p_2(&s3, &s7)) goto L10; goto L23;
L9: if (vv_p_5(&s3, &s7)) goto L10; goto L23;
L10: s4 = s4 + UINT64_C(1); goto L11;
L11: goto L3;
L12: if (vv_p_6(&s3, &(*a0), &(*a1))) goto L13; goto L24;
L13: (*a2) = UINT64_C(7); goto L14;
L14: if (vv_p_11(&s3, &s7)) goto L15; goto L20;
L15: if (!(UINT64_C(0) < s7.len)) goto L22; s6 = s7.data[UINT64_C(0)]; goto L16;
L16: (*a2) = (*a2) * UINT64_C(33); goto L17;
L17: (*a2) = (*a2) + s6; goto L18;
L18: vv_owner_drop(&(s7)); goto L19;
L19: goto L14;
L20: if (vv_p_13(&s3)) goto L21; goto L14;
L21: return true;
L22:  goto L23;
L23: vv_owner_drop(&(s7)); goto L24;
L24: vv_drop_3(&(s3)); goto L25;
L25: return false;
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
L0: s2 = UINT64_C(1); goto L1;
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

static inline bool vv_p_5(vv_type_3 *restrict a0, vv_owner *restrict a1) {
  uint64_t s2;
  goto L0;
L0: s2 = UINT64_C(0); goto L1;
L1: if (vv_p_3(&(*a0), &(*a1), &s2)) goto L2; goto L3;
L2: return true;
L3: return false;
}

static inline bool vv_p_6(vv_type_3 *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2) {
  uint64_t s3;
  uint64_t s4;
  uint64_t s5;
  uint64_t s6;
  uint64_t s7;
  vv_owner s8;
  goto L0;
L0: if ((*a2) == UINT64_C(0)) goto L29; goto L1;
L1: s4 = (*a1) - UINT64_C(1); goto L2;
L2: s3 = UINT64_C(0); goto L3;
L3: if (s3 < (*a1)) goto L4; goto L29;
L4: s5 = s3 * UINT64_C(13); goto L5;
L5: s5 = s5 + UINT64_C(7); goto L6;
L6: s5 = s5 & s4; goto L7;
L7: if ((*a2) < UINT64_C(3)) goto L8; goto L12;
L8: s6 = s4 - s5; goto L9;
L9: s6 = vv_select((*a2) == UINT64_C(2), s5, s6); goto L10;
L10: if (vv_p_7(&(*a0), &s5, &s6)) goto L11; goto L28;
L11: goto L25;
L12: if ((*a2) == UINT64_C(7)) goto L24; goto L13;
L13: if ((*a2) < UINT64_C(5)) goto L14; goto L16;
L14: s7 = vv_select((*a2) == UINT64_C(4), UINT64_C(1), UINT64_C(0)); goto L15;
L15: goto L19;
L16: s7 = s3 & UINT64_C(1); goto L17;
L17: if ((*a2) == UINT64_C(6)) goto L18; goto L19;
L18: s5 = vv_select(s7 == UINT64_C(0), UINT64_C(0), s4); goto L19;
L19: if (s7 == UINT64_C(0)) goto L20; goto L22;
L20: if (vv_p_8(&(*a0), &s5, &s8)) goto L21; goto L28;
L21: if (vv_p_5(&(*a0), &s8)) goto L25; goto L27;
L22: if (vv_p_10(&(*a0), &s5, &s8)) goto L23; goto L28;
L23: if (vv_p_2(&(*a0), &s8)) goto L25; goto L27;
L24: if (vv_p_10(&(*a0), &(*a1), &s8)) goto L27; goto L25;
L25: s3 = s3 + UINT64_C(1); goto L26;
L26: goto L3;
L27: vv_owner_drop(&(s8)); goto L28;
L28: return false;
L29: return true;
}

static inline bool vv_p_7(vv_type_3 *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2) {
  vv_slots s3;
  uint64_t s4;
  uint64_t s5;
  uint64_t s6;
  uint64_t s7;
  uint64_t s8;
  goto L0;
L0: s3 = (*a0).f0; s4 = (*a0).f1; goto L1;
L1: s5 = s3.len; goto L2;
L2: if ((*a1) < s5) goto L3; goto L13;
L3: if ((*a2) < s5) goto L4; goto L13;
L4: s6 = s3.cap; goto L5;
L5: s6 = s6 - UINT64_C(1); goto L6;
L6: s7 = s4 + (*a1); goto L7;
L7: s7 = s7 & s6; goto L8;
L8: s8 = s4 + (*a2); goto L9;
L9: s8 = s8 & s6; goto L10;
L10: if (!(vv_slots_has(&s3, s7) && vv_slots_has(&s3, s8))) goto L13; { uint64_t * old = (((vv_owner *)s3.data)[s7]).data; (((vv_owner *)s3.data)[s7]).data = (((vv_owner *)s3.data)[s8]).data; (((vv_owner *)s3.data)[s8]).data = old; } { size_t old = (((vv_owner *)s3.data)[s7]).len; (((vv_owner *)s3.data)[s7]).len = (((vv_owner *)s3.data)[s8]).len; (((vv_owner *)s3.data)[s8]).len = old; } goto L11;
L11: (*a0).f0 = s3; (*a0).f1 = s4; goto L12;
L12: return true;
L13: (*a0).f0 = s3; (*a0).f1 = s4; goto L14;
L14: return false;
}

static inline bool vv_p_8(vv_type_3 *restrict a0, uint64_t *restrict a1, vv_owner *restrict a2) {
  uint64_t s3;
  goto L0;
L0: s3 = UINT64_C(1); goto L1;
L1: if (vv_p_9(&(*a0), &(*a1), &s3, &(*a2))) goto L2; goto L3;
L2: return true;
L3: return false;
}

static inline bool vv_p_9(vv_type_3 *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2, vv_owner *restrict a3) {
  vv_slots s4;
  uint64_t s5;
  uint64_t s6;
  uint64_t s7;
  uint64_t s8;
  uint64_t s9;
  uint64_t s10;
  goto L0;
L0: s4 = (*a0).f0; s5 = (*a0).f1; goto L1;
L1: s6 = s4.len; goto L2;
L2: if ((*a1) < s6) goto L3; goto L21;
L3: s7 = s4.cap; goto L4;
L4: s7 = s7 - UINT64_C(1); goto L5;
L5: s8 = s5 + (*a1); goto L6;
L6: s8 = s8 & s7; goto L7;
L7: if ((*a2) == UINT64_C(0)) goto L12; goto L8;
L8: s9 = s5; goto L9;
L9: s10 = s5 + UINT64_C(1); goto L10;
L10: s10 = s10 & s7; goto L11;
L11: goto L16;
L12: s9 = s6 - UINT64_C(1); goto L13;
L13: s9 = s5 + s9; goto L14;
L14: s9 = s9 & s7; goto L15;
L15: s10 = s5; goto L16;
L16: if (s8 == s9) goto L18; goto L17;
L17: if (!(vv_slots_has(&s4, s8) && vv_slots_has(&s4, s9))) goto L21; { uint64_t * old = (((vv_owner *)s4.data)[s8]).data; (((vv_owner *)s4.data)[s8]).data = (((vv_owner *)s4.data)[s9]).data; (((vv_owner *)s4.data)[s9]).data = old; } { size_t old = (((vv_owner *)s4.data)[s8]).len; (((vv_owner *)s4.data)[s8]).len = (((vv_owner *)s4.data)[s9]).len; (((vv_owner *)s4.data)[s9]).len = old; } goto L18;
L18: if (!(vv_slots_has(&s4, s9))) goto L21; (*a3) = ((vv_owner *)s4.data)[s9]; vv_slots_vacate(&s4, s9); goto L19;
L19: (*a0).f0 = s4; (*a0).f1 = s10; goto L20;
L20: return true;
L21: (*a0).f0 = s4; (*a0).f1 = s5; goto L22;
L22: return false;
}

static inline bool vv_p_10(vv_type_3 *restrict a0, uint64_t *restrict a1, vv_owner *restrict a2) {
  uint64_t s3;
  goto L0;
L0: s3 = UINT64_C(0); goto L1;
L1: if (vv_p_9(&(*a0), &(*a1), &s3, &(*a2))) goto L2; goto L3;
L2: return true;
L3: return false;
}

static inline bool vv_p_11(vv_type_3 *restrict a0, vv_owner *restrict a1) {
  uint64_t s2;
  goto L0;
L0: s2 = UINT64_C(1); goto L1;
L1: if (vv_p_12(&(*a0), &(*a1), &s2)) goto L2; goto L3;
L2: return true;
L3: return false;
}

static inline bool vv_p_12(vv_type_3 *restrict a0, vv_owner *restrict a1, uint64_t *restrict a2) {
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

static inline bool vv_p_13(vv_type_3 *restrict a0) {
  vv_slots s1;
  uint64_t s2;
  goto L0;
L0: s1 = (*a0).f0; s2 = (*a0).f1; goto L1;
L1: if (!(s1.len == 0)) goto L3; vv_slots_free(&s1); goto L2;
L2: return true;
L3: (*a0).f0 = s1; (*a0).f1 = s2; goto L4;
L4: return false;
}

bool vive_swap_owner(uint64_t x0, uint64_t x1, uint64_t *result) {
  uint64_t x2;
  if (!vv_p_0(&x0, &x1, &x2)) return false;
  *result = x2;
  return true;
}

