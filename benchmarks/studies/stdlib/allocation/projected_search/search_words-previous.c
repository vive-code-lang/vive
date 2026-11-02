#include "values.h"
#include <string.h>

typedef const vv_buffer *vv_ref_2;
typedef const uint64_t *vv_ref_3;
static inline void vv_drop_1(vv_buffer *p) {
  vv_buffer_free(p);
}

static inline bool vv_p_0(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2);
static inline bool vv_p_1(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3);
static inline bool vv_p_2(const vv_ref_2 *restrict a0, const vv_ref_2 *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3, uint64_t *restrict a4);
static inline bool vv_p_3(const vv_ref_2 *restrict a0, uint64_t *restrict a1, vv_ref_3 *restrict a2);
static inline bool vv_p_4(const vv_ref_2 *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2, const vv_ref_3 *restrict a3, uint64_t *restrict a4);
static inline bool vv_p_5(const vv_ref_2 *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2, vv_slice *restrict a3);
static inline bool vv_p_6(const vv_slice *restrict a0, const vv_ref_3 *restrict a1, uint64_t *restrict a2);
static inline bool vv_p_7(const vv_slice *restrict a0, const vv_ref_3 *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3);
static inline bool vv_p_8(const vv_ref_3 *restrict a0, const vv_ref_3 *restrict a1, uint64_t *restrict a2);
static inline bool vv_p_9(const vv_ref_2 *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2, const vv_ref_3 *restrict a3, uint64_t *restrict a4);
static inline bool vv_p_10(const vv_slice *restrict a0, const vv_ref_3 *restrict a1, uint64_t *restrict a2);
static inline bool vv_p_11(const vv_ref_2 *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2, const vv_ref_3 *restrict a3, uint64_t *restrict a4, uint64_t *restrict a5);
static inline bool vv_p_12(const vv_slice *restrict a0, const vv_ref_3 *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3);
static inline bool vv_p_13(const vv_ref_3 *restrict a0, const vv_ref_3 *restrict a1, uint64_t *restrict a2);

static inline bool vv_p_0(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2) {
  vv_buffer s3;
  vv_buffer s4;
  vv_ref_2 s5;
  vv_ref_2 s6;
  uint64_t s7;
  uint64_t s8;
  uint64_t s9;
  uint64_t s10;
  uint64_t s11;
  uint64_t s12;
  uint64_t s13;
  uint64_t s14;
  goto L0;
L0: if (vv_buffer_init(&s3, (*a0), sizeof(uint64_t))) goto L1; goto L38;
L1: if (vv_buffer_init(&s4, (*a0), sizeof(uint64_t))) goto L2; goto L37;
L2: s9 = UINT64_C(0); goto L3;
L3: s10 = UINT64_C(0); goto L4;
L4: s11 = UINT64_C(0); goto L5;
L5: s12 = UINT64_C(0); goto L6;
L6: s13 = UINT64_C(0); goto L7;
L7: if (s9 < (*a0)) goto L8; goto L19;
L8: if (vv_p_1(&s9, &s10, &s12, &s13)) goto L9; goto L36;
L9: s7 = s12; goto L10;
L10: s8 = s13; goto L11;
L11: if (!(s3.len < s3.cap)) goto L32; ((uint64_t *)s3.data)[s3.len++] = s7; goto L12;
L12: if (!(s4.len < s4.cap)) goto L35; ((uint64_t *)s4.data)[s4.len++] = s8; goto L13;
L13: s9 = s9 + UINT64_C(1); goto L14;
L14: s11 = s11 + UINT64_C(1); goto L15;
L15: if (s11 == UINT64_C(3)) goto L16; goto L7;
L16: s11 = UINT64_C(0); goto L17;
L17: s10 = s10 + UINT64_C(1); goto L18;
L18: goto L7;
L19: s5 = &s3; goto L20;
L20: s6 = &s4; goto L21;
L21: (*a2) = UINT64_C(0); goto L22;
L22: if (vv_p_2(&s5, &s6, &(*a0), &(*a1), &(*a2))) goto L23; goto L28;
L23:  goto L24;
L24:  goto L25;
L25: vv_drop_1(&(s4)); goto L26;
L26: vv_drop_1(&(s3)); goto L27;
L27: return true;
L28:  goto L29;
L29:  goto L30;
L30:  goto L31;
L31: goto L36;
L32:  goto L33;
L33:  goto L34;
L34: goto L36;
L35:  goto L36;
L36: vv_drop_1(&(s4)); goto L37;
L37: vv_drop_1(&(s3)); goto L38;
L38: return false;
}

static inline bool vv_p_1(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3) {
  uint64_t s4;
  goto L0;
L0: (*a2) = (*a1) + (*a1); goto L1;
L1: s4 = (*a0) & UINT64_C(1); goto L2;
L2: (*a3) = (*a2) + s4; goto L3;
L3: return true;
}

static inline bool vv_p_2(const vv_ref_2 *restrict a0, const vv_ref_2 *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3, uint64_t *restrict a4) {
  uint64_t s5;
  uint64_t s6;
  uint64_t s7;
  uint64_t s8;
  uint64_t s9;
  uint64_t s10;
  uint64_t s11;
  uint64_t s12;
  uint64_t s13;
  vv_ref_3 s14;
  goto L0;
L0: s5 = UINT64_C(0); goto L1;
L1: s11 = UINT64_C(0); goto L2;
L2: (*a4) = UINT64_C(0); goto L3;
L3: s7 = UINT64_C(0); goto L4;
L4: s8 = (*a2); goto L5;
L5: s13 = (*a2) - UINT64_C(1); goto L6;
L6: s12 = (*a3) & UINT64_C(1); goto L7;
L7: if (s5 < (*a2)) goto L8; goto L43;
L8: if (s12 == UINT64_C(0)) goto L9; goto L11;
L9: s6 = s5; goto L10;
L10: goto L14;
L11: s6 = s5 * UINT64_C(2654435761); goto L12;
L12: s6 = s6 + UINT64_C(109); goto L13;
L13: s6 = s6 & s13; goto L14;
L14: if ((*a3) < UINT64_C(2)) goto L19; goto L15;
L15: s7 = s6 - UINT64_C(32); goto L16;
L16: s7 = vv_select(s6 < UINT64_C(32), UINT64_C(0), s7); goto L17;
L17: s8 = s6 + UINT64_C(33); goto L18;
L18: s8 = vv_select((*a2) < s8, (*a2), s8); goto L19;
L19: if (vv_p_3(&(*a1), &s6, &s14)) goto L20; goto L42;
L20: if (s11 == UINT64_C(0)) goto L22; goto L21;
L21: if (s11 == UINT64_C(1)) goto L25; goto L28;
L22: s9 = UINT64_C(0); goto L23;
L23: if (vv_p_4(&(*a0), &s7, &s8, &s14, &s10)) goto L24; goto L41;
L24: goto L29;
L25: s9 = UINT64_C(0); goto L26;
L26: if (vv_p_9(&(*a0), &s7, &s8, &s14, &s10)) goto L27; goto L41;
L27: goto L29;
L28: if (vv_p_11(&(*a0), &s7, &s8, &s14, &s10, &s9)) goto L29; goto L41;
L29:  goto L30;
L30: (*a4) = (*a4) * UINT64_C(33); goto L31;
L31: (*a4) = (*a4) + s10; goto L32;
L32: (*a4) = (*a4) * UINT64_C(33); goto L33;
L33: (*a4) = (*a4) + s9; goto L34;
L34:  goto L35;
L35:  goto L36;
L36: s5 = s5 + UINT64_C(1); goto L37;
L37: s11 = s11 + UINT64_C(1); goto L38;
L38: if (s11 == UINT64_C(3)) goto L39; goto L7;
L39: s11 = UINT64_C(0); goto L40;
L40: goto L7;
L41:  goto L42;
L42: return false;
L43: return true;
}

static inline bool vv_p_3(const vv_ref_2 *restrict a0, uint64_t *restrict a1, vv_ref_3 *restrict a2) {
  goto L0;
L0: if (!((*a1) < (*(*a0)).len)) goto L2; (*a2) = &((const uint64_t *)(*(*a0)).data)[(*a1)]; goto L1;
L1: return true;
L2: return false;
}

static inline bool vv_p_4(const vv_ref_2 *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2, const vv_ref_3 *restrict a3, uint64_t *restrict a4) {
  vv_slice s5;
  goto L0;
L0: if (vv_p_5(&(*a0), &(*a1), &(*a2), &s5)) goto L1; goto L6;
L1: if (vv_p_6(&s5, &(*a3), &(*a4))) goto L2; goto L5;
L2:  goto L3;
L3: (*a4) = (*a4) + (*a1); goto L4;
L4: return true;
L5:  goto L6;
L6: return false;
}

static inline bool vv_p_5(const vv_ref_2 *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2, vv_slice *restrict a3) {
  uint64_t s4;
  goto L0;
L0: if ((*a1) <= (*a2)) goto L1; goto L4;
L1: s4 = (*a2) - (*a1); goto L2;
L2: if (vv_slice_open(&(*a3), (*(*a0)).data, (*(*a0)).len, (*a1), s4, sizeof(uint64_t))) goto L3; goto L4;
L3: return true;
L4: return false;
}

static inline bool vv_p_6(const vv_slice *restrict a0, const vv_ref_3 *restrict a1, uint64_t *restrict a2) {
  uint64_t s3;
  goto L0;
L0: s3 = UINT64_C(1); goto L1;
L1: if (vv_p_7(&(*a0), &(*a1), &s3, &(*a2))) goto L2; goto L3;
L2: return true;
L3: return false;
}

static inline bool vv_p_7(const vv_slice *restrict a0, const vv_ref_3 *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3) {
  uint64_t s4;
  uint64_t s5;
  uint64_t s6;
  uint64_t s7;
  vv_ref_3 s8;
  goto L0;
L0: s4 = (*a0).len; goto L1;
L1: (*a3) = UINT64_C(0); goto L2;
L2: if (s4 == UINT64_C(0)) goto L19; goto L3;
L3: if (UINT64_C(1) < s4) goto L4; goto L13;
L4: s5 = s4 >> (UINT64_C(1) & 63); goto L5;
L5: s6 = (*a3) + s5; goto L6;
L6: if (!(s6 < (*a0).len)) goto L20; s8 = &((const uint64_t *)(*a0).data)[s6]; goto L7;
L7: s7 = UINT64_C(1); goto L8;
L8: if (vv_p_8(&s8, &(*a1), &s7)) goto L9; goto L9;
L9:  goto L10;
L10: (*a3) = vv_select(s7 < (*a2), s6, (*a3)); goto L11;
L11: s4 = s4 - s5; goto L12;
L12: goto L3;
L13: if (!((*a3) < (*a0).len)) goto L20; s8 = &((const uint64_t *)(*a0).data)[(*a3)]; goto L14;
L14: s7 = UINT64_C(1); goto L15;
L15: if (vv_p_8(&s8, &(*a1), &s7)) goto L16; goto L16;
L16:  goto L17;
L17: s6 = (*a3) + UINT64_C(1); goto L18;
L18: (*a3) = vv_select(s7 < (*a2), s6, (*a3)); goto L19;
L19: return true;
L20:  goto L21;
L21: return false;
}

static inline bool vv_p_8(const vv_ref_3 *restrict a0, const vv_ref_3 *restrict a1, uint64_t *restrict a2) {
  uint64_t s3;
  uint64_t s4;
  goto L0;
L0: s3 = *(*a0); goto L1;
L1: s4 = *(*a1); goto L2;
L2: (*a2) = (s3 >= s4) + (s3 > s4); goto L3;
L3: return true;
}

static inline bool vv_p_9(const vv_ref_2 *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2, const vv_ref_3 *restrict a3, uint64_t *restrict a4) {
  vv_slice s5;
  goto L0;
L0: if (vv_p_5(&(*a0), &(*a1), &(*a2), &s5)) goto L1; goto L6;
L1: if (vv_p_10(&s5, &(*a3), &(*a4))) goto L2; goto L5;
L2:  goto L3;
L3: (*a4) = (*a4) + (*a1); goto L4;
L4: return true;
L5:  goto L6;
L6: return false;
}

static inline bool vv_p_10(const vv_slice *restrict a0, const vv_ref_3 *restrict a1, uint64_t *restrict a2) {
  uint64_t s3;
  goto L0;
L0: s3 = UINT64_C(2); goto L1;
L1: if (vv_p_7(&(*a0), &(*a1), &s3, &(*a2))) goto L2; goto L3;
L2: return true;
L3: return false;
}

static inline bool vv_p_11(const vv_ref_2 *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2, const vv_ref_3 *restrict a3, uint64_t *restrict a4, uint64_t *restrict a5) {
  vv_slice s6;
  goto L0;
L0: if (vv_p_5(&(*a0), &(*a1), &(*a2), &s6)) goto L1; goto L6;
L1: if (vv_p_12(&s6, &(*a3), &(*a4), &(*a5))) goto L2; goto L5;
L2:  goto L3;
L3: (*a4) = (*a4) + (*a1); goto L4;
L4: return true;
L5:  goto L6;
L6: return false;
}

static inline bool vv_p_12(const vv_slice *restrict a0, const vv_ref_3 *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3) {
  vv_ref_3 s4;
  uint64_t s5;
  goto L0;
L0: if (vv_p_6(&(*a0), &(*a1), &(*a2))) goto L1; goto L11;
L1: s5 = (*a0).len; goto L2;
L2: if ((*a2) < s5) goto L3; goto L8;
L3: if (!((*a2) < (*a0).len)) goto L10; s4 = &((const uint64_t *)(*a0).data)[(*a2)]; goto L4;
L4: (*a3) = UINT64_C(1); goto L5;
L5: if (vv_p_13(&s4, &(*a1), &(*a3))) goto L6; goto L6;
L6:  goto L7;
L7: return true;
L8: (*a3) = UINT64_C(0); goto L9;
L9: return true;
L10:  goto L11;
L11: return false;
}

static inline bool vv_p_13(const vv_ref_3 *restrict a0, const vv_ref_3 *restrict a1, uint64_t *restrict a2) {
  uint64_t s3;
  uint64_t s4;
  goto L0;
L0: s3 = *(*a0); goto L1;
L1: s4 = *(*a1); goto L2;
L2: (*a2) = vv_select(s3 == s4, UINT64_C(1), UINT64_C(0)); goto L3;
L3: return true;
}

bool vive_search_words(uint64_t x0, uint64_t x1, uint64_t *result) {
  uint64_t x2;
  if (!vv_p_0(&x0, &x1, &x2)) return false;
  *result = x2;
  return true;
}

