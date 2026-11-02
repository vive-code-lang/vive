#include "vive_core.h"
#include <string.h>

static inline void vv_drop_2(vv_buffer *p) {
  while (p->len) { vv_owner_drop(&(((vv_owner *)(*p).data)[--p->len])); }
  vv_buffer_free(p);
}
static inline void vv_drop_3(vv_compact *p) {
  for (size_t i = p->storage.len; i-- > p->read;) { vv_owner_drop(&(((vv_owner *)p->storage.data)[i])); }
  for (size_t i = p->kept; i-- > 0;) { vv_owner_drop(&(((vv_owner *)p->storage.data)[i])); }
  vv_buffer_free(&p->storage);
}

static inline bool vv_p_0(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3, uint64_t *restrict a4);
static inline bool vv_p_1(uint64_t *restrict a0, vv_owner *restrict a1);
static inline bool vv_p_2(vv_compact *restrict a0, vv_buffer *restrict a1);

static inline bool vv_p_0(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3, uint64_t *restrict a4) {
  vv_buffer s5;
  vv_compact s6;
  vv_owner s7;
  uint64_t s8;
  uint64_t s9;
  uint64_t s10;
  uint64_t s11;
  goto L0;
L0: if (vv_buffer_init(&s5, (*a0), sizeof(vv_owner))) goto L1; goto L49;
L1: s8 = UINT64_C(0); goto L2;
L2: s9 = UINT64_C(7); goto L3;
L3: if (s8 < (*a0)) goto L4; goto L8;
L4: if (vv_p_1(&s8, &s7)) goto L5; goto L35;
L5: if (!(s5.len < s5.cap)) goto L44; ((vv_owner *)s5.data)[s5.len++] = s7; goto L6;
L6: s8 = s8 + UINT64_C(1); goto L7;
L7: goto L3;
L8: s6 = (vv_compact){.storage = s5}; goto L9;
L9: if ((*a1) == UINT64_C(0)) goto L14; goto L10;
L10: if (!(s6.read < s6.storage.len)) goto L14; s7 = ((vv_owner *)s6.storage.data)[s6.read++]; goto L11;
L11: vv_owner_drop(&(s7)); goto L12;
L12: (*a1) = (*a1) - UINT64_C(1); goto L13;
L13: goto L9;
L14: if ((*a2) == UINT64_C(0)) goto L15; goto L17;
L15: if (!(s6.read < s6.storage.len)) goto L31; s7 = ((vv_owner *)s6.storage.data)[s6.read++]; goto L16;
L16: ((vv_owner *)s6.storage.data)[s6.kept++] = s7; goto L26;
L17: if ((*a2) == UINT64_C(1)) goto L18; goto L19;
L18: if (vv_p_1(&(*a3), &s7)) goto L21; goto L33;
L19: if ((*a2) == UINT64_C(2)) goto L20; goto L22;
L20: if (!(s6.read < s6.storage.len)) goto L31; s7 = ((vv_owner *)s6.storage.data)[s6.read++]; goto L21;
L21: if (!(s6.kept < s6.read)) goto L28; ((vv_owner *)s6.storage.data)[s6.kept++] = s7; goto L26;
L22: if (!(s6.read < s6.storage.len)) goto L31; s7 = ((vv_owner *)s6.storage.data)[s6.read++]; goto L23;
L23: ((vv_owner *)s6.storage.data)[s6.kept++] = s7; goto L24;
L24: if (vv_p_1(&(*a3), &s7)) goto L25; goto L33;
L25: if (!(s6.kept < s6.read)) goto L28; ((vv_owner *)s6.storage.data)[s6.kept++] = s7; goto L26;
L26: s9 = s9 + UINT64_C(21); goto L27;
L27: goto L34;
L28: vv_owner_drop(&(s7)); goto L29;
L29: s9 = s9 + UINT64_C(31); goto L30;
L30: goto L34;
L31: s9 = s9 + UINT64_C(15); goto L32;
L32: goto L34;
L33: s9 = s9 + UINT64_C(81); goto L34;
L34: if (vv_p_2(&s6, &s5)) goto L35; goto L35;
L35: if (!(s5.len != 0)) goto L46; s7 = ((vv_owner *)s5.data)[--s5.len]; goto L36;
L36: if (!(UINT64_C(0) < s7.len)) goto L44; s10 = s7.data[UINT64_C(0)]; goto L37;
L37: if (!(UINT64_C(1) < s7.len)) goto L44; s11 = s7.data[UINT64_C(1)]; goto L38;
L38: s9 = s9 * UINT64_C(33); goto L39;
L39: s9 = s9 + s10; goto L40;
L40: s9 = s9 * UINT64_C(33); goto L41;
L41: s9 = s9 + s11; goto L42;
L42: vv_owner_drop(&(s7)); goto L43;
L43: goto L35;
L44: vv_owner_drop(&(s7)); goto L45;
L45: goto L35;
L46: (*a4) = s9; goto L47;
L47: vv_drop_2(&(s5)); goto L48;
L48: return true;
L49: return false;
}

static inline bool vv_p_1(uint64_t *restrict a0, vv_owner *restrict a1) {
  uint64_t s2;
  goto L0;
L0: s2 = (*a0) ^ UINT64_C(90); goto L1;
L1: if (vv_owner_from(&(*a1), (const uint64_t[]){(*a0), s2}, 2)) goto L2; goto L3;
L2: return true;
L3: return false;
}

static inline bool vv_p_2(vv_compact *restrict a0, vv_buffer *restrict a1) {
  vv_owner s2;
  goto L0;
L0: if (!((*a0).kept == (*a0).read || (*a0).read == (*a0).storage.len)) goto L1; (*a1) = (*a0).storage; (*a1).len -= (*a0).read - (*a0).kept; goto L3;
L1: if (!((*a0).read < (*a0).storage.len)) goto L0; s2 = ((vv_owner *)(*a0).storage.data)[(*a0).read++]; goto L2;
L2: ((vv_owner *)(*a0).storage.data)[(*a0).kept++] = s2; goto L1;
L3: return true;
}

bool vive_probe(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t *result) {
  uint64_t x4;
  if (!vv_p_0(&x0, &x1, &x2, &x3, &x4)) return false;
  *result = x4;
  return true;
}

