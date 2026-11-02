#include "values.h"
#include <string.h>

typedef struct {
  uint64_t f0;
} vv_type_1;
static inline void vv_drop_1(vv_type_1 *p) {

}

static inline bool vv_p_0(uint64_t a0, uint64_t *restrict a1);
static inline bool vv_p_1(vv_type_1 *restrict a0, uint64_t *restrict a1);

static inline bool vv_p_0(uint64_t a0, uint64_t *restrict a1) {
  vv_type_1 s2;
  uint64_t s3;
  goto L0;
L0: s3 = a0; goto L1;
L1: s2.f0 = s3; goto L2;
L2: if (vv_p_1(&s2, &(*a1))) goto L3; goto L4;
L3: return true;
L4: return false;
}

static inline bool vv_p_1(vv_type_1 *restrict a0, uint64_t *restrict a1) {
  goto L0;
L0: (*a1) = (*a0).f0; goto L1;
L1: return true;
}

bool vive_drive(uint64_t x0, uint64_t *result) {
  uint64_t x1;
  if (!vv_p_0(x0, &x1)) return false;
  *result = x1;
  return true;
}

