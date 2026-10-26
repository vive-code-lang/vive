#include "capacity_trace.h"
#include "values.h"
#include <string.h>

typedef struct {
  vv_buffer f0;
  vv_buffer f1;
} vv_type_3;
static inline void vv_drop_2(vv_buffer *p) {
  while (p->len) { vv_owner_drop(&(((vv_owner *)(*p).data)[--p->len])); }
  vv_buffer_free(p);
}
static inline void vv_drop_3(vv_type_3 *p) {
  vv_drop_2(&(p->f1));
  vv_drop_2(&(p->f0));
}

static inline bool vv_p_0(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2);
static inline bool vv_p_1(vv_type_3 *restrict a0, uint64_t *restrict a1);
static inline bool vv_p_2(vv_type_3 *restrict a0, uint64_t *restrict a1);
static inline bool vv_p_3(vv_type_3 *restrict a0, vv_owner *restrict a1);
static inline bool vv_p_4(vv_type_3 *restrict a0, vv_owner *restrict a1);
static inline bool vv_p_5(vv_buffer *restrict a0, vv_owner *restrict a1);
static inline bool vv_p_6(vv_buffer *restrict a0);
static inline bool vv_p_7(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3, uint64_t *restrict a4);
static inline bool vv_p_8(vv_type_3 *restrict a0, vv_owner *restrict a1, uint64_t *restrict a2);
static inline bool vv_p_9(vv_type_3 *restrict a0, vv_owner *restrict a1, uint64_t *restrict a2);
static inline bool vv_p_10(vv_owner *restrict a0, uint64_t *restrict a1);
static inline bool vv_p_11(vv_type_3 *restrict a0);
static inline bool vv_p_12(vv_type_3 *restrict a0);

static inline bool vv_p_0(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2) {
  vv_type_3 s3;
  vv_owner s4;
  uint64_t s5;
  uint64_t s6;
  uint64_t s7;
  uint64_t s8;
  uint64_t s9;
  uint64_t s10;
  uint64_t s11;
  uint64_t s12;
  uint64_t s13;
  goto L0;
L0: s6 = UINT64_C(0); goto L1;
L1: s8 = UINT64_C(0); goto L2;
L2: s13 = UINT64_C(0); goto L3;
L3: s11 = UINT64_C(0); goto L4;
L4: s9 = (*a0) >> (UINT64_C(1) & 63); goto L5;
L5: s10 = (*a0) >> (UINT64_C(2) & 63); goto L6;
L6: s7 = vv_select((*a0) < UINT64_C(16), (*a0), UINT64_C(16)); goto L7;
L7: if (vv_p_1(&s3, &s7)) goto L8; goto L37;
L8: if (s8 < (*a0)) goto L9; goto L21;
L9: s12 = s8 ^ UINT64_C(90); goto L10;
L10: if (vv_owner_from(&s4, (const uint64_t[]){s8, s12}, 2)) goto L11; goto L36;
L11: if (vv_p_3(&s3, &s4)) goto L12; goto L35;
L12: s8 = s8 + UINT64_C(1); goto L13;
L13: if (vv_p_7(&(*a1), &s8, &s9, &s10, &s11)) goto L14; goto L36;
L14: if (s11 == UINT64_C(0)) goto L8; goto L15;
L15: if (vv_p_8(&s3, &s4, &s5)) goto L16; goto L33;
L16:  goto L17;
L17: if (vv_p_10(&s4, &s6)) goto L18; goto L36;
L18: s13 = s13 + UINT64_C(1); goto L19;
L19: s11 = s11 - UINT64_C(1); goto L20;
L20: goto L14;
L21: if ((*a1) == UINT64_C(3)) goto L29; goto L22;
L22: if (vv_p_8(&s3, &s4, &s5)) goto L23; goto L27;
L23:  goto L24;
L24: if (vv_p_10(&s4, &s6)) goto L25; goto L36;
L25: s13 = s13 + UINT64_C(1); goto L26;
L26: goto L22;
L27: if (s5 == UINT64_C(0)) goto L28; goto L33;
L28:  goto L29;
L29: front_cap=s3.f0.cap; back_cap=s3.f1.cap; live_count=s3.f0.len+s3.f1.len; if (vv_p_11(&s3)) goto L30; goto L30;
L30: (*a2) = s6 * UINT64_C(33); goto L31;
L31: (*a2) = (*a2) + s13; goto L32;
L32: return true;
L33:  goto L34;
L34: goto L36;
L35: vv_owner_drop(&(s4)); goto L36;
L36: front_cap=s3.f0.cap; back_cap=s3.f1.cap; live_count=s3.f0.len+s3.f1.len; if (vv_p_11(&s3)) goto L37; goto L37;
L37: return false;
}

static inline bool vv_p_1(vv_type_3 *restrict a0, uint64_t *restrict a1) {
  goto L0;
L0: if (vv_p_2(&(*a0), &(*a1))) goto L1; goto L2;
L1: return true;
L2: return false;
}

static inline bool vv_p_2(vv_type_3 *restrict a0, uint64_t *restrict a1) {
  vv_buffer s2;
  vv_buffer s3;
  goto L0;
L0: if (vv_buffer_init(&s2, (*a1), sizeof(vv_owner))) goto L1; goto L5;
L1: if (vv_buffer_init(&s3, (*a1), sizeof(vv_owner))) goto L2; goto L4;
L2: (*a0).f0 = s2; (*a0).f1 = s3; goto L3;
L3: return true;
L4: if (!(s2.len == 0)) goto L4; vv_buffer_free(&s2); goto L5;
L5: return false;
}

static inline bool vv_p_3(vv_type_3 *restrict a0, vv_owner *restrict a1) {
  goto L0;
L0: if (vv_p_4(&(*a0), &(*a1))) goto L1; goto L2;
L1: return true;
L2: return false;
}

static inline bool vv_p_4(vv_type_3 *restrict a0, vv_owner *restrict a1) {
  vv_buffer s2;
  vv_buffer s3;
  goto L0;
L0: s2 = (*a0).f0; s3 = (*a0).f1; goto L1;
L1: if (vv_p_5(&s3, &(*a1))) goto L2; goto L4;
L2: (*a0).f0 = s2; (*a0).f1 = s3; goto L3;
L3: return true;
L4: (*a0).f0 = s2; (*a0).f1 = s3; goto L5;
L5: return false;
}

static inline bool vv_p_5(vv_buffer *restrict a0, vv_owner *restrict a1) {
  goto L0;
L0: if (vv_p_6(&(*a0))) goto L1; goto L3;
L1: if (!((*a0).len < (*a0).cap)) goto L3; ((vv_owner *)(*a0).data)[(*a0).len++] = (*a1); goto L2;
L2: return true;
L3: return false;
}

static inline bool vv_p_6(vv_buffer *restrict a0) {
  uint64_t s1;
  uint64_t s2;
  uint64_t s3;
  goto L0;
L0: s1 = (*a0).len; goto L1;
L1: s2 = (*a0).cap; goto L2;
L2: if (s1 < s2) goto L9; goto L3;
L3: if (s2 == UINT64_C(0)) goto L4; goto L6;
L4: s3 = UINT64_C(4); goto L5;
L5: goto L8;
L6: if (s2 <= UINT64_C(9223372036854775807)) goto L7; goto L10;
L7: s3 = s2 + s2; goto L8;
L8: if (vv_buffer_reserve(&(*a0), s3, sizeof(vv_owner))) goto L9; goto L10;
L9: return true;
L10: return false;
}

static inline bool vv_p_7(uint64_t *restrict a0, uint64_t *restrict a1, uint64_t *restrict a2, uint64_t *restrict a3, uint64_t *restrict a4) {
  uint64_t s5;
  goto L0;
L0: (*a4) = UINT64_C(0); goto L1;
L1: if ((*a0) == UINT64_C(0)) goto L10; goto L2;
L2: if ((*a0) == UINT64_C(1)) goto L3; goto L6;
L3: s5 = (*a1) & UINT64_C(255); goto L4;
L4: (*a4) = vv_select(s5 == UINT64_C(0), UINT64_C(256), UINT64_C(0)); goto L5;
L5: return true;
L6: if ((*a0) == UINT64_C(2)) goto L7; goto L9;
L7: (*a4) = vv_select(UINT64_C(1024) < (*a1), UINT64_C(1), UINT64_C(0)); goto L8;
L8: return true;
L9: (*a4) = vv_select((*a1) == (*a2), (*a3), UINT64_C(0)); goto L10;
L10: return true;
}

static inline bool vv_p_8(vv_type_3 *restrict a0, vv_owner *restrict a1, uint64_t *restrict a2) {
  goto L0;
L0: if (vv_p_9(&(*a0), &(*a1), &(*a2))) goto L1; goto L2;
L1: return true;
L2: return false;
}

static inline bool vv_p_9(vv_type_3 *restrict a0, vv_owner *restrict a1, uint64_t *restrict a2) {
  vv_buffer s3;
  vv_buffer s4;
  uint64_t s5;
  vv_owner s6;
  goto L0;
L0: s3 = (*a0).f0; s4 = (*a0).f1; goto L1;
L1: (*a2) = UINT64_C(0); goto L2;
L2: s5 = s3.len; goto L3;
L3: if (s5 == UINT64_C(0)) goto L4; goto L9;
L4: s5 = s4.len; goto L5;
L5: if (s5 == UINT64_C(0)) goto L13; goto L6;
L6: ++refills; relocated+=s5; if (vv_buffer_reserve(&s3, s5, sizeof(vv_owner))) goto L7; goto L12;
L7: if (!(s4.len != 0)) goto L9; s6 = ((vv_owner *)s4.data)[--s4.len]; goto L8;
L8: if (!(s3.len < s3.cap)) goto L8; ((vv_owner *)s3.data)[s3.len++] = s6; goto L7;
L9: if (!(s3.len != 0)) goto L9; (*a1) = ((vv_owner *)s3.data)[--s3.len]; goto L10;
L10: (*a0).f0 = s3; (*a0).f1 = s4; goto L11;
L11: return true;
L12: (*a2) = UINT64_C(1); goto L13;
L13: (*a0).f0 = s3; (*a0).f1 = s4; goto L14;
L14: return false;
}

static inline bool vv_p_10(vv_owner *restrict a0, uint64_t *restrict a1) {
  uint64_t s2;
  uint64_t s3;
  goto L0;
L0: if (!(UINT64_C(0) < (*a0).len)) goto L8; s2 = (*a0).data[UINT64_C(0)]; goto L1;
L1: if (!(UINT64_C(1) < (*a0).len)) goto L8; s3 = (*a0).data[UINT64_C(1)]; goto L2;
L2: vv_owner_drop(&((*a0))); goto L3;
L3: (*a1) = (*a1) * UINT64_C(33); goto L4;
L4: (*a1) = (*a1) + s2; goto L5;
L5: (*a1) = (*a1) * UINT64_C(33); goto L6;
L6: (*a1) = (*a1) + s3; goto L7;
L7: return true;
L8: vv_owner_drop(&((*a0))); goto L9;
L9: return false;
}

static inline bool vv_p_11(vv_type_3 *restrict a0) {
  goto L0;
L0: if (vv_p_12(&(*a0))) goto L1; goto L1;
L1: return true;
}

static inline bool vv_p_12(vv_type_3 *restrict a0) {
  vv_buffer s1;
  vv_buffer s2;
  vv_owner s3;
  uint64_t s4;
  uint64_t s5;
  goto L0;
L0: s1 = (*a0).f0; s2 = (*a0).f1; goto L1;
L1: if (!(s1.len != 0)) goto L4; s3 = ((vv_owner *)s1.data)[--s1.len]; goto L2;
L2: vv_owner_drop(&(s3)); goto L3;
L3: goto L1;
L4: if (!(s1.len == 0)) goto L4; vv_buffer_free(&s1); goto L5;
L5: s4 = UINT64_C(0); goto L6;
L6: s5 = s2.len; goto L7;
L7: if (s4 < s5) goto L8; goto L13;
L8: s5 = s5 - UINT64_C(1); goto L9;
L9: if (s4 < s5) goto L10; goto L13;
L10: if (!(s4 < s2.len && s5 < s2.len)) goto L10; { uint64_t * old = (((vv_owner *)s2.data)[s4]).data; (((vv_owner *)s2.data)[s4]).data = (((vv_owner *)s2.data)[s5]).data; (((vv_owner *)s2.data)[s5]).data = old; } { size_t old = (((vv_owner *)s2.data)[s4]).len; (((vv_owner *)s2.data)[s4]).len = (((vv_owner *)s2.data)[s5]).len; (((vv_owner *)s2.data)[s5]).len = old; } goto L11;
L11: s4 = s4 + UINT64_C(1); goto L12;
L12: goto L7;
L13: if (!(s2.len != 0)) goto L16; s3 = ((vv_owner *)s2.data)[--s2.len]; goto L14;
L14: vv_owner_drop(&(s3)); goto L15;
L15: goto L13;
L16: if (!(s2.len == 0)) goto L16; vv_buffer_free(&s2); goto L17;
L17: return true;
}

bool vive_fifo_owners(uint64_t x0, uint64_t x1, uint64_t *result) {
  uint64_t x2;
  if (!vv_p_0(&x0, &x1, &x2)) return false;
  *result = x2;
  return true;
}


int main(int argc, char **argv) {
    uint64_t h=0,n=strtoull(argv[1],0,10),m=strtoull(argv[2],0,10);
    if (!vive_fifo_owners(n,m,&h)) return 1;
    printf("%" PRIu64 " %zu %zu %zu %zu %zu %zu\n", h, front_cap, back_cap, live_count, refills, relocated, released);
}
