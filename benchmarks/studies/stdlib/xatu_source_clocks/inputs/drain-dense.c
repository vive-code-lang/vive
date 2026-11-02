void xatu_drain_clock_start(void);
void xatu_drain_clock_stop(void);
#include "values.h"
#include <string.h>

typedef struct {
  vv_buffer f0;
  uint64_t f1;
  uint64_t f2;
} vv_type_2;
typedef const uint64_t *vv_ref_3;
static inline void vv_drop_1(vv_buffer *p) {
  vv_buffer_free(p);
}
static inline void vv_drop_2(vv_type_2 *p) {
  vv_drop_1(&(p->f0));
}

static inline bool vv_p_0(uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3, uint64_t a4, uint64_t a5, uint64_t a6, uint64_t *restrict a7);
static inline bool vv_p_1(vv_type_2 *restrict a0, uint64_t a1);
static inline bool vv_p_2(vv_buffer *restrict a0, uint64_t *restrict a1);
static inline bool vv_p_3(vv_type_2 *restrict a0, uint64_t *restrict a1, uint64_t a2);
static inline bool vv_p_4(vv_buffer *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2);
static inline bool vv_p_5(vv_buffer *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2);
__attribute__((noinline)) bool xatu_drain(vv_type_2 *restrict a0, uint64_t a1, uint64_t a2, uint64_t a3, uint64_t a4, uint64_t *restrict a5);
static inline bool vv_p_7(uint64_t a0, uint64_t *restrict a1);
static inline bool vv_p_8(vv_buffer *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3, uint64_t a4);

static inline bool vv_p_0(uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3, uint64_t a4, uint64_t a5, uint64_t a6, uint64_t *restrict a7) {
  vv_type_2 s8;
  vv_buffer s9;
  uint64_t s10;
  uint64_t s11;
  uint64_t s12;
  uint64_t s13;
  uint64_t s14;
  uint64_t s15;
  uint64_t s16;
  uint64_t s17;
  goto L0;
L0: if (vv_p_1(&s8, a0)) goto L1; goto L34;
L1: s10 = UINT64_C(0); goto L2;
L2: if (s10 < a1) goto L3; goto L13;
L3: s12 = s10 & UINT64_C(3); goto L4;
L4: s13 = s10 << (UINT64_C(3) & 63); goto L5;
L5: s13 = s13 + s12; goto L6;
L6: s11 = UINT64_C(0) ^ ((UINT64_C(0) - (uint64_t)(s10 < a2)) & UINT64_C(1)); goto L10;
 s11 = UINT64_C(1); goto L8;
L8: goto L10;
 s11 = UINT64_C(0); goto L10;
L10: if (vv_p_3(&s8, &s13, s11)) goto L11; goto L33;
L11: s10 = s10 + UINT64_C(1); goto L12;
L12: goto L2;
L13: s17 = UINT64_C(0); goto L14;
L14: xatu_drain_clock_start(); int timed_ok=xatu_drain(&s8, a3, a4, a5, a6, &s17); xatu_drain_clock_stop(); if (timed_ok) goto L15; goto L33;
L15: s9 = s8.f0; s14 = s8.f1; s15 = s8.f2; goto L16;
L16: s16 = s9.len; goto L17;
L17: s16 = s16 - UINT64_C(1); goto L18;
L18: s17 = s17 * UINT64_C(33); goto L19;
L19: s17 = s17 + s15; goto L20;
L20: s13 = UINT64_C(0); goto L21;
L21: if (s15 == UINT64_C(0)) goto L28; goto L22;
L22: if (vv_p_4(&s9, &s14, &s13)) goto L23; goto L31;
L23: if (vv_p_7(s13, &s17)) goto L24; goto L31;
L24: s14 = s14 + UINT64_C(1); goto L25;
L25: s14 = s14 & s16; goto L26;
L26: s15 = s15 - UINT64_C(1); goto L27;
L27: goto L21;
L28: vv_drop_1(&(s9)); goto L29;
L29: (*a7) = s17; goto L30;
L30: return true;
L31: vv_drop_1(&(s9)); goto L32;
L32: goto L34;
L33: vv_drop_2(&(s8)); goto L34;
L34: return false;
}

static inline bool vv_p_1(vv_type_2 *restrict a0, uint64_t a1) {
  vv_buffer s2;
  uint64_t s3;
  uint64_t s4;
  uint64_t s5;
  goto L0;
L0: s3 = UINT64_C(0); goto L1;
L1: s4 = UINT64_C(0); goto L2;
L2: s5 = UINT64_C(0); goto L3;
L3: if (a1 == UINT64_C(0)) goto L9; goto L4;
L4: s5 = UINT64_C(1); goto L5;
L5: if (a1 <= s5) goto L9; goto L6;
L6: if (s5 <= UINT64_C(9223372036854775807)) goto L7; goto L14;
L7: s5 = s5 + s5; goto L8;
L8: goto L5;
L9: if (vv_buffer_init(&s2, s5, sizeof(uint64_t))) goto L10; goto L14;
L10: if (vv_p_2(&s2, &s5)) goto L11; goto L13;
L11: (*a0).f0 = s2; (*a0).f1 = s3; (*a0).f2 = s4; goto L12;
L12: return true;
L13: vv_drop_1(&(s2)); goto L14;
L14: return false;
}

static inline bool vv_p_2(vv_buffer *restrict a0, uint64_t *restrict a1) {
  uint64_t s2;
  uint64_t s3;
  goto L0;
L0: if (vv_buffer_reserve(&(*a0), (*a1), sizeof(uint64_t))) goto L1; goto L9;
L1: s2 = (*a0).len; goto L2;
L2: if (s2 < (*a1)) goto L3; goto L7;
L3: s3 = UINT64_C(0); goto L4;
L4: if (!((*a0).len < (*a0).cap)) goto L8; ((uint64_t *)(*a0).data)[(*a0).len++] = s3; goto L5;
L5: s2 = s2 + UINT64_C(1); goto L6;
L6: goto L2;
L7: return true;
L8:  goto L9;
L9: return false;
}

static inline bool vv_p_3(vv_type_2 *restrict a0, uint64_t *restrict a1, uint64_t a2) {
  uint64_t s6;
  uint64_t s7;
  uint64_t s8;
  uint64_t s9;
  uint64_t s10;
  uint64_t s11;
  goto L0;
L0: goto L1;
L1: s6 = ((*a0).f0).len; goto L2;
L2: if (((*a0).f2) < s6) goto L16; goto L3;
L3: if (s6 <= UINT64_C(9223372036854775807)) goto L4; goto L29;
L4: s7 = s6 + s6; goto L5;
L5: s7 = vv_select(s6 == UINT64_C(0), UINT64_C(4), s7); goto L6;
L6: if (vv_p_2(&((*a0).f0), &s7)) goto L7; goto L29;
L7: s9 = UINT64_C(0); goto L8;
L8: s11 = UINT64_C(0); goto L9;
L9: if (s9 < ((*a0).f1)) goto L10; goto L15;
L10: if (vv_p_4(&((*a0).f0), &s9, &s11)) goto L11; goto L29;
L11: s10 = s6 + s9; goto L12;
L12: if (vv_p_5(&((*a0).f0), &s10, &s11)) goto L13; goto L29;
L13: s9 = s9 + UINT64_C(1); goto L14;
L14: goto L9;
L15: s6 = s7; goto L16;
L16: s8 = s6 - UINT64_C(1); goto L17;
L17: if (a2 == UINT64_C(0)) goto L23; goto L18;
L18: s10 = ((*a0).f1) - UINT64_C(1); goto L19;
L19: s10 = s10 & s8; goto L20;
L20: if (vv_p_5(&((*a0).f0), &s10, &(*a1))) goto L21; goto L29;
L21: ((*a0).f1) = s10; goto L22;
L22: goto L26;
L23: s10 = ((*a0).f1) + ((*a0).f2); goto L24;
L24: s10 = s10 & s8; goto L25;
L25: if (vv_p_5(&((*a0).f0), &s10, &(*a1))) goto L26; goto L29;
L26: ((*a0).f2) = ((*a0).f2) + UINT64_C(1); goto L27;
L27: goto L28;
L28: return true;
L29: goto L30;
L30: return false;
}

static inline bool vv_p_4(vv_buffer *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2) {
  vv_ref_3 s3;
  goto L0;
L0: if (!((*a1) < (*a0).len)) goto L4; s3 = &((const uint64_t *)(*a0).data)[(*a1)]; goto L1;
L1: (*a2) = *s3; goto L2;
L2:  goto L3;
L3: return true;
L4: return false;
}

static inline bool vv_p_5(vv_buffer *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2) {
  goto L0;
L0: if (!((*a1) < (*a0).len)) goto L2; { uint64_t old = ((uint64_t *)(*a0).data)[(*a1)]; ((uint64_t *)(*a0).data)[(*a1)] = (*a2); (*a2) = old; } goto L1;
L1: return true;
L2: return false;
}

__attribute__((noinline)) bool xatu_drain(vv_type_2 *restrict a0, uint64_t a1, uint64_t a2, uint64_t a3, uint64_t a4, uint64_t *restrict a5) {
  uint64_t s9;
  uint64_t s10;
  uint64_t s11;
  uint64_t s12;
  uint64_t s13;
  uint64_t s14;
  uint64_t s15;
  uint64_t s16;
  uint64_t s17;
  uint64_t s18;
  uint64_t s19;
  uint64_t s20;
  uint64_t s21;
  goto L0;
L0: goto L1;
L1: if (a1 <= a2) goto L2; goto L53;
L2: if (a2 <= ((*a0).f2)) goto L3; goto L53;
L3: s9 = ((*a0).f0).len; goto L4;
L4: s9 = s9 - UINT64_C(1); goto L5;
L5: s10 = a1; goto L6;
L6: s11 = a2; goto L7;
L7: s12 = UINT64_C(0); goto L8;
L8: (*a5) = UINT64_C(11); goto L9;
L9: s15 = UINT64_C(0); goto L10;
L10: if (s12 < a4) goto L11; goto L30;
L11: s13 = s11 - s10; goto L12;
L12: (*a5) = (*a5) * UINT64_C(33); goto L13;
L13: (*a5) = (*a5) + s13; goto L14;
L14: if (s10 == s11) goto L30; goto L15;
L15: if (a3 == UINT64_C(0)) goto L19; goto L16;
L16: if (a3 == UINT64_C(1)) goto L22; goto L17;
L17: s14 = s12 & UINT64_C(1); goto L18;
L18: if (s14 == UINT64_C(0)) goto L19; goto L22;
L19: s14 = s10; goto L20;
L20: s10 = s10 + UINT64_C(1); goto L21;
L21: goto L24;
L22: s11 = s11 - UINT64_C(1); goto L23;
L23: s14 = s11; goto L24;
L24: s14 = ((*a0).f1) + s14; goto L25;
L25: s14 = s14 & s9; goto L26;
L26: if (vv_p_4(&((*a0).f0), &s14, &s15)) goto L27; goto L55;
L27: if (vv_p_7(s15, &(*a5))) goto L28; goto L55;
L28: s12 = s12 + UINT64_C(1); goto L29;
L29: goto L10;
L30: s15 = vv_select(s10 == s11, UINT64_C(7), UINT64_C(9)); goto L31;
L31: (*a5) = (*a5) * UINT64_C(33); goto L32;
L32: (*a5) = (*a5) + s15; goto L33;
L33: s16 = a2 - a1; goto L34;
L34: if (s16 == UINT64_C(0)) goto L51; goto L35;
L35: s17 = ((*a0).f2) - a2; goto L36;
L36: if (a1 < s17) goto L37; goto L45;
L37: s18 = ((*a0).f1) + a1; goto L38;
L38: s18 = s18 - UINT64_C(1); goto L39;
L39: s19 = s18 + s16; goto L40;
L40: ((*a0).f1) = ((*a0).f1) + s16; goto L41;
L41: ((*a0).f1) = ((*a0).f1) & s9; goto L42;
L42: s20 = a1; goto L43;
L43: s21 = UINT64_C(18446744073709551615); goto L44;
L44: goto L49;
L45: s18 = ((*a0).f1) + a2; goto L46;
L46: s19 = ((*a0).f1) + a1; goto L47;
L47: s20 = s17; goto L48;
L48: s21 = UINT64_C(1); goto L49;
L49: if (vv_p_8(&((*a0).f0), &s18, &s19, &s20, s21)) goto L50; goto L55;
L50: ((*a0).f2) = ((*a0).f2) - s16; goto L51;
L51: goto L52;
L52: return true;
L53: (*a5) = UINT64_C(13); goto L54;
L54: goto L51;
L55: goto L56;
L56: return false;
}

static inline bool vv_p_7(uint64_t a0, uint64_t *restrict a1) {
  uint64_t s2;
  uint64_t s3;
  goto L0;
L0: s2 = a0 >> (UINT64_C(3) & 63); goto L1;
L1: s3 = a0 & UINT64_C(7); goto L2;
L2: (*a1) = (*a1) * UINT64_C(33); goto L3;
L3: (*a1) = (*a1) + s2; goto L4;
L4: (*a1) = (*a1) * UINT64_C(33); goto L5;
L5: (*a1) = (*a1) + s3; goto L6;
L6: return true;
}

static inline bool vv_p_8(vv_buffer *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3, uint64_t a4) {
  uint64_t s5;
  uint64_t s6;
  uint64_t s7;
  uint64_t s8;
  uint64_t s9;
  uint64_t s10;
  uint64_t s11;
  uint64_t s12;
  goto L0;
L0: s5 = (*a0).len; goto L1;
L1: s6 = s5 - UINT64_C(1); goto L2;
L2: if ((*a3) == UINT64_C(0)) goto L26; goto L3;
L3: s7 = (*a1) & s6; goto L4;
L4: s8 = (*a2) & s6; goto L5;
L5: if (a4 == UINT64_C(1)) goto L6; goto L15;
L6: s9 = s5 - s7; goto L7;
L7: s10 = s5 - s8; goto L8;
L8: s11 = vv_select(s9 < s10, s9, s10); goto L9;
L9: s11 = vv_select((*a3) < s11, (*a3), s11); goto L10;
L10: s12 = s7 + s11; goto L11;
L11: if (vv_buffer_copy_within(&(*a0), s7, s12, s8, sizeof(uint64_t))) goto L12; goto L27;
L12: (*a1) = s12; goto L13;
L13: (*a2) = s8 + s11; goto L14;
L14: goto L24;
L15: s12 = s7 + UINT64_C(1); goto L16;
L16: s10 = s8 + UINT64_C(1); goto L17;
L17: s11 = vv_select(s12 < s10, s12, s10); goto L18;
L18: s11 = vv_select((*a3) < s11, (*a3), s11); goto L19;
L19: s7 = s12 - s11; goto L20;
L20: s8 = s10 - s11; goto L21;
L21: if (vv_buffer_copy_within(&(*a0), s7, s12, s8, sizeof(uint64_t))) goto L22; goto L27;
L22: (*a1) = s7 - UINT64_C(1); goto L23;
L23: (*a2) = s8 - UINT64_C(1); goto L24;
L24: (*a3) = (*a3) - s11; goto L25;
L25: goto L2;
L26: return true;
L27: return false;
}

bool vive_drain(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t *result) {
  uint64_t x7;
  if (!vv_p_0(x0, x1, x2, x3, x4, x5, x6, &x7)) return false;
  *result = x7;
  return true;
}

