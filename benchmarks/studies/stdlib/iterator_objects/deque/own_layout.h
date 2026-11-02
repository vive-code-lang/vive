#include "values.h"
#include <string.h>
#include "host_owned_storage.h"
extern void vive_rust_drop_doc(void *);
typedef struct { _Alignas(8) unsigned char bytes[64]; } vv_type_0;
_Static_assert(sizeof(vv_type_0) == 64 && _Alignof(vv_type_0) == 8, "Rust target geometry");
typedef struct {
  vv_slots f0;
  uint64_t f1;
} vv_type_3;
typedef const vv_type_3 *vv_ref_4;
typedef const vv_slots *vv_ref_5;
typedef const vv_type_0 *vv_ref_6;
typedef const uint64_t *vv_ref_7;
static inline void vv_drop_1(vv_slots *p) {
  for (size_t i = p->cap; i-- > 0;) if (p->used[i]) { vive_rust_drop_doc(&(((vv_type_0 *)(*p).data)[i])); }
  vv_host_slots_free(p, sizeof(vv_type_0), _Alignof(vv_type_0));
}
static inline void vv_drop_3(vv_type_3 *p) {
  vv_drop_1(&(p->f0));
}

