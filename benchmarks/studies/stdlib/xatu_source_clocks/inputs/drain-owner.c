void xatu_drain_clock_start(void);
void xatu_drain_clock_stop(void);
#include "values.h"
#include <string.h>

typedef struct {
  vv_owner f0;
  uint64_t f1;
  uint64_t f2;
} vv_type_2;
static inline void vv_drop_2(vv_type_2 *p) {
  vv_owner_drop(&(p->f0));
}

static inline bool vv_p_0(uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3, uint64_t a4, uint64_t a5, uint64_t a6, uint64_t *restrict a7);
static inline bool vv_p_1(vv_type_2 *restrict a0, uint64_t a1);
static inline bool vv_p_2(vv_type_2 *restrict a0, uint64_t a1, uint64_t a2);
__attribute__((noinline)) bool xatu_drain(vv_type_2 *restrict a0, uint64_t a1, uint64_t a2, uint64_t a3, uint64_t a4, uint64_t *restrict a5);
static inline bool vv_p_4(uint64_t a0, uint64_t *restrict a1);

static inline bool vv_p_0(uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3, uint64_t a4, uint64_t a5, uint64_t a6, uint64_t *restrict a7) {
  vv_type_2 s8;
  vv_owner s9;
  uint64_t s10;
  uint64_t s11;
  uint64_t s12;
  uint64_t s13;
  uint64_t s14;
  uint64_t s15;
  uint64_t s16;
  uint64_t s17;
  goto L0;
L0: if (vv_p_1(&s8, a0)) goto L1; goto L33;
L1: s10 = UINT64_C(0); goto L2;
L2: if (s10 < a1) goto L3; goto L13;
L3: s12 = s10 & UINT64_C(3); goto L4;
L4: s13 = s10 << (UINT64_C(3) & 63); goto L5;
L5: s13 = s13 + s12; goto L6;
L6: s11 = UINT64_C(0) ^ ((UINT64_C(0) - (uint64_t)(s10 < a2)) & UINT64_C(1)); goto L10;
 s11 = UINT64_C(1); goto L8;
L8: goto L10;
 s11 = UINT64_C(0); goto L10;
L10: if (vv_p_2(&s8, s13, s11)) goto L11; goto L32;
L11: s10 = s10 + UINT64_C(1); goto L12;
L12: goto L2;
L13: s17 = UINT64_C(0); goto L14;
L14: xatu_drain_clock_start(); int timed_ok=xatu_drain(&s8, a3, a4, a5, a6, &s17); xatu_drain_clock_stop(); if (timed_ok) goto L15; goto L32;
L15: s9 = s8.f0; s14 = s8.f1; s15 = s8.f2; goto L16;
L16: s16 = s9.len; goto L17;
L17: s16 = s16 - UINT64_C(1); goto L18;
L18: s17 = s17 * UINT64_C(33); goto L19;
L19: s17 = s17 + s15; goto L20;
L20: if (s15 == UINT64_C(0)) goto L27; goto L21;
L21: if (!(s14 < s9.len)) goto L30; s13 = s9.data[s14]; goto L22;
L22: if (vv_p_4(s13, &s17)) goto L23; goto L30;
L23: s14 = s14 + UINT64_C(1); goto L24;
L24: s14 = s14 & s16; goto L25;
L25: s15 = s15 - UINT64_C(1); goto L26;
L26: goto L20;
L27: vv_owner_drop(&(s9)); goto L28;
L28: (*a7) = s17; goto L29;
L29: return true;
L30: vv_owner_drop(&(s9)); goto L31;
L31: goto L33;
L32: vv_drop_2(&(s8)); goto L33;
L33: return false;
}

static inline bool vv_p_1(vv_type_2 *restrict a0, uint64_t a1) {
  vv_owner s2;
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
L6: if (s5 <= UINT64_C(9223372036854775807)) goto L7; goto L12;
L7: s5 = s5 + s5; goto L8;
L8: goto L5;
L9: if (vv_owner_new(&s2, s5)) goto L10; goto L12;
L10: (*a0).f0 = s2; (*a0).f1 = s3; (*a0).f2 = s4; goto L11;
L11: return true;
L12: return false;
}

static inline bool vv_p_2(vv_type_2 *restrict a0, uint64_t a1, uint64_t a2) {
  uint64_t s6;
  uint64_t s7;
  uint64_t s8;
  uint64_t s9;
  uint64_t s10;
  uint64_t s11;
  goto L0;
L0: goto L1;
L1: s6 = ((*a0).f0).len; goto L2;
L2: if (((*a0).f2) < s6) goto L15; goto L3;
L3: if (s6 <= UINT64_C(9223372036854775807)) goto L4; goto L28;
L4: s7 = s6 + s6; goto L5;
L5: s7 = vv_select(s6 == UINT64_C(0), UINT64_C(4), s7); goto L6;
L6: if (vv_owner_grow(&((*a0).f0), s7)) goto L7; goto L28;
L7: s9 = UINT64_C(0); goto L8;
L8: if (s9 < ((*a0).f1)) goto L9; goto L14;
L9: if (!(s9 < ((*a0).f0).len)) goto L28; s11 = ((*a0).f0).data[s9]; goto L10;
L10: s10 = s6 + s9; goto L11;
L11: if (!(s10 < ((*a0).f0).len)) goto L28; ((*a0).f0).data[s10] = s11; goto L12;
L12: s9 = s9 + UINT64_C(1); goto L13;
L13: goto L8;
L14: s6 = s7; goto L15;
L15: s8 = s6 - UINT64_C(1); goto L16;
L16: if (a2 == UINT64_C(0)) goto L22; goto L17;
L17: s10 = ((*a0).f1) - UINT64_C(1); goto L18;
L18: s10 = s10 & s8; goto L19;
L19: if (!(s10 < ((*a0).f0).len)) goto L28; ((*a0).f0).data[s10] = a1; goto L20;
L20: ((*a0).f1) = s10; goto L21;
L21: goto L25;
L22: s10 = ((*a0).f1) + ((*a0).f2); goto L23;
L23: s10 = s10 & s8; goto L24;
L24: if (!(s10 < ((*a0).f0).len)) goto L28; ((*a0).f0).data[s10] = a1; goto L25;
L25: ((*a0).f2) = ((*a0).f2) + UINT64_C(1); goto L26;
L26: goto L27;
L27: return true;
L28: goto L29;
L29: return false;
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
L1: if (a1 <= a2) goto L2; goto L60;
L2: if (a2 <= ((*a0).f2)) goto L3; goto L60;
L3: s9 = ((*a0).f0).len; goto L4;
L4: s9 = s9 - UINT64_C(1); goto L5;
L5: s10 = a1; goto L6;
L6: s11 = a2; goto L7;
L7: s12 = UINT64_C(0); goto L8;
L8: (*a5) = UINT64_C(11); goto L9;
L9: if (s12 < a4) goto L10; goto L29;
L10: s13 = s11 - s10; goto L11;
L11: (*a5) = (*a5) * UINT64_C(33); goto L12;
L12: (*a5) = (*a5) + s13; goto L13;
L13: if (s10 == s11) goto L29; goto L14;
L14: if (a3 == UINT64_C(0)) goto L18; goto L15;
L15: if (a3 == UINT64_C(1)) goto L21; goto L16;
L16: s14 = s12 & UINT64_C(1); goto L17;
L17: if (s14 == UINT64_C(0)) goto L18; goto L21;
L18: s14 = s10; goto L19;
L19: s10 = s10 + UINT64_C(1); goto L20;
L20: goto L23;
L21: s11 = s11 - UINT64_C(1); goto L22;
L22: s14 = s11; goto L23;
L23: s14 = ((*a0).f1) + s14; goto L24;
L24: s14 = s14 & s9; goto L25;
L25: if (!(s14 < ((*a0).f0).len)) goto L62; s15 = ((*a0).f0).data[s14]; goto L26;
L26: if (vv_p_4(s15, &(*a5))) goto L27; goto L62;
L27: s12 = s12 + UINT64_C(1); goto L28;
L28: goto L9;
L29: s15 = vv_select(s10 == s11, UINT64_C(7), UINT64_C(9)); goto L30;
L30: (*a5) = (*a5) * UINT64_C(33); goto L31;
L31: (*a5) = (*a5) + s15; goto L32;
L32: s16 = a2 - a1; goto L33;
L33: if (s16 == UINT64_C(0)) goto L58; goto L34;
L34: s17 = ((*a0).f2) - a2; goto L35;
L35: if (a1 < s17) goto L36; goto L44;
L36: s18 = ((*a0).f1) + a1; goto L37;
L37: s18 = s18 - UINT64_C(1); goto L38;
L38: s19 = s18 + s16; goto L39;
L39: ((*a0).f1) = ((*a0).f1) + s16; goto L40;
L40: ((*a0).f1) = ((*a0).f1) & s9; goto L41;
L41: s20 = a1; goto L42;
L42: s21 = UINT64_C(18446744073709551615); goto L43;
L43: goto L48;
L44: s18 = ((*a0).f1) + a2; goto L45;
L45: s19 = ((*a0).f1) + a1; goto L46;
L46: s20 = s17; goto L47;
L47: s21 = UINT64_C(1); goto L48;
L48: if (s20 == UINT64_C(0)) goto L57; goto L49;
L49: s18 = s18 & s9; goto L50;
L50: s19 = s19 & s9; goto L51;
L51: if (!(s18 < ((*a0).f0).len)) goto L62; s15 = ((*a0).f0).data[s18]; goto L52;
L52: if (!(s19 < ((*a0).f0).len)) goto L62; ((*a0).f0).data[s19] = s15; goto L53;
L53: s18 = s18 + s21; goto L54;
L54: s19 = s19 + s21; goto L55;
L55: s20 = s20 - UINT64_C(1); goto L56;
L56: goto L48;
L57: ((*a0).f2) = ((*a0).f2) - s16; goto L58;
L58: goto L59;
L59: return true;
L60: (*a5) = UINT64_C(13); goto L61;
L61: goto L58;
L62: goto L63;
L63: return false;
}

static inline bool vv_p_4(uint64_t a0, uint64_t *restrict a1) {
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

bool vive_drain(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t *result) {
  uint64_t x7;
  if (!vv_p_0(x0, x1, x2, x3, x4, x5, x6, &x7)) return false;
  *result = x7;
  return true;
}

