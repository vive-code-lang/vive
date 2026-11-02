#include "own_layout.h"

static inline bool vv_p_0(vv_type_3 *restrict a0, vv_type_0 *restrict a1, uint64_t *restrict a2);
static inline bool vv_p_1(vv_type_3 *restrict a0, vv_type_0 *restrict a1, uint64_t *restrict a2);
static inline bool vv_p_2(vv_type_3 *restrict a0, uint64_t *restrict a1);
static inline bool vv_p_3(vv_type_3 *restrict a0, vv_type_0 *restrict a1);
static inline bool vv_p_4(vv_type_3 *restrict a0, vv_type_0 *restrict a1, uint64_t *restrict a2);
static inline bool vv_p_5(vv_slots *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2);
static inline bool vv_p_6(vv_type_3 *restrict a0, vv_type_0 *restrict a1);
static inline bool vv_p_7(vv_type_3 *restrict a0, vv_type_0 *restrict a1, uint64_t *restrict a2);

static inline bool vv_p_0(vv_type_3 *restrict a0, vv_type_0 *restrict a1, uint64_t *restrict a2) {
  goto L0;
L0: if (vv_p_1(&(*a0), &(*a1), &(*a2))) goto L1; goto L3;
L1:  goto L2;
L2: return true;
L3:  goto L4;
L4: return false;
}

static inline bool vv_p_1(vv_type_3 *restrict a0, vv_type_0 *restrict a1, uint64_t *restrict a2) {
  uint64_t s3;
  goto L0;
L0: if (vv_p_2(&(*a0), &s3)) goto L1; goto L6;
L1: if (vv_p_3(&(*a0), &(*a1))) goto L2; goto L6;
L2: if (s3 < (*a2)) goto L5; goto L3;
L3: if (vv_p_6(&(*a0), &(*a1))) goto L4; goto L5;
L4: vive_rust_drop_doc(&((*a1))); goto L5;
L5: return true;
L6: return false;
}

static inline bool vv_p_2(vv_type_3 *restrict a0, uint64_t *restrict a1) {
  vv_slots s2;
  uint64_t s3;
  goto L0;
L0: s2 = (*a0).f0; s3 = (*a0).f1; goto L1;
L1: (*a1) = s2.len; goto L2;
L2: (*a0).f0 = s2; (*a0).f1 = s3; goto L3;
L3: return true;
}

static inline bool vv_p_3(vv_type_3 *restrict a0, vv_type_0 *restrict a1) {
  uint64_t s2;
  goto L0;
L0: s2 = UINT64_C(0); goto L1;
L1: if (vv_p_4(&(*a0), &(*a1), &s2)) goto L2; goto L3;
L2: return true;
L3: return false;
}

static inline bool vv_p_4(vv_type_3 *restrict a0, vv_type_0 *restrict a1, uint64_t *restrict a2) {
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
L4: if (vv_p_5(&s3, &s4, &s6)) goto L5; goto L17;
L5: s7 = s6 - UINT64_C(1); goto L6;
L6: if ((*a2) == UINT64_C(0)) goto L12; goto L7;
L7: s8 = s4 - UINT64_C(1); goto L8;
L8: s8 = s8 & s7; goto L9;
L9: if (!(vv_slots_vacant(&s3, s8))) goto L17; memcpy(&(((vv_type_0 *)s3.data)[s8]), &((*a1)), sizeof(vv_type_0)); vv_slots_occupy(&s3, s8); goto L10;
L10: s4 = s8; goto L11;
L11: goto L15;
L12: s8 = s4 + s5; goto L13;
L13: s8 = s8 & s7; goto L14;
L14: if (!(vv_slots_vacant(&s3, s8))) goto L17; memcpy(&(((vv_type_0 *)s3.data)[s8]), &((*a1)), sizeof(vv_type_0)); vv_slots_occupy(&s3, s8); goto L15;
L15: (*a0).f0 = s3; (*a0).f1 = s4; goto L16;
L16: return true;
L17: (*a0).f0 = s3; (*a0).f1 = s4; goto L18;
L18: return false;
}

static inline bool vv_p_5(vv_slots *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2) {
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
L5: if (vv_host_slots_reserve(&(*a0), s3, sizeof(vv_type_0), _Alignof(vv_type_0))) goto L6; goto L22;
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
L17: if (!(vv_slots_has(&(*a0), s4) && vv_slots_vacant(&(*a0), s6))) goto L18; memcpy(&(((vv_type_0 *)(*a0).data)[s6]), &(((vv_type_0 *)(*a0).data)[s4]), sizeof(vv_type_0)); vv_slots_occupy(&(*a0), s6); vv_slots_vacate(&(*a0), s4); goto L18;
L18: s4 = s4 + UINT64_C(1); goto L19;
L19: goto L15;
L20: (*a2) = s3; goto L21;
L21: return true;
L22: return false;
}

static inline bool vv_p_6(vv_type_3 *restrict a0, vv_type_0 *restrict a1) {
  uint64_t s2;
  goto L0;
L0: s2 = UINT64_C(1); goto L1;
L1: if (vv_p_7(&(*a0), &(*a1), &s2)) goto L2; goto L3;
L2: return true;
L3: return false;
}

static inline bool vv_p_7(vv_type_3 *restrict a0, vv_type_0 *restrict a1, uint64_t *restrict a2) {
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
L6: if (!(vv_slots_has(&s3, s4))) goto L16; memcpy(&((*a1)), &(((vv_type_0 *)s3.data)[s4]), sizeof(vv_type_0)); vv_slots_vacate(&s3, s4); goto L7;
L7: s4 = s4 + UINT64_C(1); goto L8;
L8: s4 = s4 & s7; goto L9;
L9: goto L14;
L10: s5 = s5 - UINT64_C(1); goto L11;
L11: s8 = s4 + s5; goto L12;
L12: s8 = s8 & s7; goto L13;
L13: if (!(vv_slots_has(&s3, s8))) goto L16; memcpy(&((*a1)), &(((vv_type_0 *)s3.data)[s8]), sizeof(vv_type_0)); vv_slots_vacate(&s3, s8); goto L14;
L14: (*a0).f0 = s3; (*a0).f1 = s4; goto L15;
L15: return true;
L16: (*a0).f0 = s3; (*a0).f1 = s4; goto L17;
L17: return false;
}

_Static_assert(sizeof(vv_type_3) > 0, "positive argument object");
_Static_assert(sizeof(vv_type_0) > 0, "positive argument object");
_Static_assert(sizeof(uint64_t) > 0, "positive argument object");
uint32_t vive_host_DocQueue_push_back_window(void *p0, void *p1, uint64_t *p2) {
  if (!vv_byte_range_valid(p0, sizeof(vv_type_3)) || (uintptr_t)p0 % _Alignof(vv_type_3) != 0 || !vv_byte_range_valid(p1, sizeof(vv_type_0)) || (uintptr_t)p1 % _Alignof(vv_type_0) != 0 || !vv_byte_range_valid(p2, sizeof(uint64_t)) || (uintptr_t)p2 % _Alignof(uint64_t) != 0 || ((uintptr_t)p0 <= (uintptr_t)p1 ? (uintptr_t)p1 - (uintptr_t)p0 < sizeof(vv_type_3) : (uintptr_t)p0 - (uintptr_t)p1 < sizeof(vv_type_0)) || ((uintptr_t)p0 <= (uintptr_t)p2 ? (uintptr_t)p2 - (uintptr_t)p0 < sizeof(vv_type_3) : (uintptr_t)p0 - (uintptr_t)p2 < sizeof(uint64_t)) || ((uintptr_t)p1 <= (uintptr_t)p2 ? (uintptr_t)p2 - (uintptr_t)p1 < sizeof(vv_type_0) : (uintptr_t)p1 - (uintptr_t)p2 < sizeof(uint64_t))) return 0;
  vv_type_3 x0; memcpy(&x0, p0, sizeof x0);
  vv_type_0 x1; memcpy(&x1, p1, sizeof x1);
  uint64_t x2; memcpy(&x2, p2, sizeof x2);
  bool ok = vv_p_0(&x0, &x1, &x2);
  memcpy(p0, &x0, sizeof x0);
  if (!ok) memcpy(p1, &x1, sizeof x1);
  return ok ? 2 : 1;
}
__attribute__((visibility("hidden"))) uint32_t vive_typed_DocQueue_push_back_window(void *p0, void *p1, uint64_t *p2) {
  vv_type_3 x0; memcpy(&x0, p0, sizeof x0);
  vv_type_0 x1; memcpy(&x1, p1, sizeof x1);
  uint64_t x2; memcpy(&x2, p2, sizeof x2);
  bool ok = vv_p_0(&x0, &x1, &x2);
  memcpy(p0, &x0, sizeof x0);
  if (!ok) memcpy(p1, &x1, sizeof x1);
  return ok ? 2 : 1;
}

