#include "values.h"
#include <string.h>



static inline bool vv_p_0(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3, uint64_t *restrict a4, uint64_t *restrict a5);
static inline bool vv_p_1(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3, uint64_t *restrict a4, uint64_t *restrict a5, uint64_t *restrict a6);

static inline bool vv_p_0(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3, uint64_t *restrict a4, uint64_t *restrict a5) {
  uint64_t s6;
  uint64_t s7;
  goto L0;
L0: s7 = UINT64_C(4); goto L1;
L1: if ((*a3) <= UINT64_C(2147483647)) goto L2; goto L7;
L2: if ((*a4) <= UINT64_C(2147483647)) goto L3; goto L7;
L3: s6 = (*a2) + UINT64_C(2147483648); goto L4;
L4: if (s6 <= UINT64_C(4294967295)) goto L5; goto L7;
L5: if (vv_p_1(&(*a0), &(*a1), &(*a2), &(*a3), &(*a4), &s7, &(*a5))) goto L6; goto L7;
L6: return true;
L7: return false;
}

static inline bool vv_p_1(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3, uint64_t *restrict a4, uint64_t *restrict a5, uint64_t *restrict a6) {
  uint64_t s7;
  uint64_t s8;
  uint64_t s9;
  uint64_t s10;
  uint64_t s11;
  uint64_t s12;
  uint64_t s13;
  uint64_t s14;
  uint64_t s15;
  uint64_t s16;
  uint64_t s17;
  goto L0;
L0: if ((*a0) <= (*a1)) goto L1; goto L65;
L1: if ((*a5) <= (*a1)) goto L2; goto L65;
L2: s7 = (*a1) - (*a5); goto L3;
L3: s10 = (*a2) ^ (*a3); goto L4;
L4: s8 = (*a2); goto L5;
L5: s9 = (*a3); goto L6;
L6: if ((*a2) < UINT64_C(9223372036854775808)) goto L8; goto L7;
L7: s8 = UINT64_C(0) - (*a2); goto L8;
L8: if ((*a3) < UINT64_C(9223372036854775808)) goto L10; goto L9;
L9: s9 = UINT64_C(0) - (*a3); goto L10;
L10: if (s8 == UINT64_C(0)) goto L15; goto L11;
L11: if (s8 <= UINT64_C(4294967295)) goto L12; goto L35;
L12: if (s9 <= UINT64_C(4294967295)) goto L13; goto L35;
L13: s11 = s9 * s8; goto L14;
L14: if (s10 < UINT64_C(9223372036854775808)) goto L16; goto L24;
L15: s11 = UINT64_C(0); goto L16;
L16: if ((*a0) <= s7) goto L17; goto L65;
L17: s13 = s7 - (*a0); goto L18;
L18: if ((*a4) <= s13) goto L19; goto L65;
L19: s13 = s13 - (*a4); goto L20;
L20: if (s11 <= s13) goto L21; goto L65;
L21: s12 = (*a0) + (*a4); goto L22;
L22: s12 = s12 + s11; goto L23;
L23: goto L63;
L24: if (s11 <= (*a4)) goto L25; goto L31;
L25: s11 = (*a4) - s11; goto L26;
L26: if ((*a0) <= s7) goto L27; goto L65;
L27: s13 = s7 - (*a0); goto L28;
L28: if (s11 <= s13) goto L29; goto L65;
L29: s12 = (*a0) + s11; goto L30;
L30: goto L63;
L31: s11 = s11 - (*a4); goto L32;
L32: if (s11 <= (*a0)) goto L33; goto L65;
L33: s12 = (*a0) - s11; goto L34;
L34: goto L62;
L35: if (s10 < UINT64_C(9223372036854775808)) goto L36; goto L46;
L36: if ((*a0) <= s7) goto L37; goto L65;
L37: s13 = s7 - (*a0); goto L38;
L38: if ((*a4) <= s13) goto L39; goto L65;
L39: s13 = s13 - (*a4); goto L40;
L40: { const uint64_t n = s13, d = s8; if (!(d != 0)) goto L65; s14 = n / d; s15 = n % d; goto L41; }
L41: if (s9 <= s14) goto L42; goto L65;
L42: s11 = s9 * s8; goto L43;
L43: s12 = (*a0) + (*a4); goto L44;
L44: s12 = s12 + s11; goto L45;
L45: goto L63;
L46: { const uint64_t n = (*a4), d = s8; if (!(d != 0)) goto L65; s14 = n / d; s15 = n % d; goto L47; }
L47: if (s9 <= s14) goto L48; goto L50;
L48: s11 = s9 * s8; goto L49;
L49: goto L25;
L50: s9 = s9 - s14; goto L51;
L51: { const uint64_t n = (*a0), d = s8; if (!(d != 0)) goto L65; s16 = n / d; s17 = n % d; goto L52; }
L52: if (s9 <= s16) goto L53; goto L57;
L53: s11 = s9 * s8; goto L54;
L54: s12 = (*a0) - s11; goto L55;
L55: s12 = s12 + s15; goto L56;
L56: goto L62;
L57: s9 = s9 - s16; goto L58;
L58: if (s9 == UINT64_C(1)) goto L59; goto L65;
L59: s11 = s8 - s17; goto L60;
L60: if (s11 <= s15) goto L61; goto L65;
L61: s12 = s15 - s11; goto L62;
L62: if (s12 <= s7) goto L63; goto L65;
L63: (*a6) = s12; goto L64;
L64: return true;
L65: return false;
}

bool vive_smacker_full_offset(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t *result) {
  uint64_t x5;
  if (!vv_p_0(&x0, &x1, &x2, &x3, &x4, &x5)) return false;
  *result = x5;
  return true;
}

