#include "own_layout.h"

__attribute__((visibility("hidden"))) uint32_t vive_typed_DocQueue_push_back_window(void *p0, void *p1, uint64_t *p2);

_Static_assert(sizeof(vv_type_3) > 0, "positive argument object");
_Static_assert(sizeof(vv_type_0) > 0, "positive argument object");
_Static_assert(sizeof(uint64_t) > 0, "positive argument object");
uint32_t vive_host_DocQueue_push_back_window(void *p0, void *p1, uint64_t *p2) {
  if (!vv_byte_range_valid(p0, sizeof(vv_type_3)) || (uintptr_t)p0 % _Alignof(vv_type_3) != 0 || !vv_byte_range_valid(p1, sizeof(vv_type_0)) || (uintptr_t)p1 % _Alignof(vv_type_0) != 0 || !vv_byte_range_valid(p2, sizeof(uint64_t)) || (uintptr_t)p2 % _Alignof(uint64_t) != 0 || ((uintptr_t)p0 <= (uintptr_t)p1 ? (uintptr_t)p1 - (uintptr_t)p0 < sizeof(vv_type_3) : (uintptr_t)p0 - (uintptr_t)p1 < sizeof(vv_type_0)) || ((uintptr_t)p0 <= (uintptr_t)p2 ? (uintptr_t)p2 - (uintptr_t)p0 < sizeof(vv_type_3) : (uintptr_t)p0 - (uintptr_t)p2 < sizeof(uint64_t)) || ((uintptr_t)p1 <= (uintptr_t)p2 ? (uintptr_t)p2 - (uintptr_t)p1 < sizeof(vv_type_0) : (uintptr_t)p1 - (uintptr_t)p2 < sizeof(uint64_t))) return 0;
  return vive_typed_DocQueue_push_back_window(p0, p1, p2);
}

