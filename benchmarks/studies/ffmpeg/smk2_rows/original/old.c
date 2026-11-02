#include "values.h"
#include <string.h>



static inline bool vv_p_0(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3, uint64_t *restrict a4, uint64_t *restrict a5);

static inline bool vv_p_0(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3, uint64_t *restrict a4, uint64_t *restrict a5) {
  uint64_t s6;
  uint64_t s7;
  uint64_t s8;
  uint64_t s9;
  goto L0;
L0: if ((*a0) <= (*a1)) goto L1; goto L24;
L1: if ((*a4) <= UINT64_C(2147483647)) goto L2; goto L24;
L2: if ((*a3) <= UINT64_C(2147483647)) goto L3; goto L24;
L3: s6 = (*a2) + UINT64_C(2147483648); goto L4;
L4: if (s6 <= UINT64_C(4294967295)) goto L5; goto L24;
L5: if (s6 < UINT64_C(2147483648)) goto L15; goto L6;
L6: s7 = (*a2) * (*a3); goto L7;
L7: s7 = s7 + (*a4); goto L8;
L8: s8 = (*a1) - (*a0); goto L9;
L9: if (s7 <= s8) goto L10; goto L24;
L10: s9 = (*a0) + s7; goto L11;
L11: s8 = (*a1) - s9; goto L12;
L12: if (UINT64_C(4) <= s8) goto L13; goto L24;
L13: (*a5) = s9; goto L14;
L14: return true;
L15: s7 = UINT64_C(0) - (*a2); goto L16;
L16: s7 = s7 * (*a3); goto L17;
L17: if (s7 <= (*a4)) goto L18; goto L20;
L18: s7 = (*a4) - s7; goto L19;
L19: goto L8;
L20: s7 = s7 - (*a4); goto L21;
L21: if (s7 <= (*a0)) goto L22; goto L24;
L22: s9 = (*a0) - s7; goto L23;
L23: goto L11;
L24: return false;
}

bool vive_smacker_full_offset(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t *result) {
  uint64_t x5;
  if (!vv_p_0(&x0, &x1, &x2, &x3, &x4, &x5)) return false;
  *result = x5;
  return true;
}

