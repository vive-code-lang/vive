#include "unit.c"
#include <stdint.h>
uintptr_t first_endpoint(const vv_slice *view) {
    const vv_owner *item;
    return FIRST(view,&item) ? (uintptr_t)item : 0;
}
uintptr_t last_endpoint(const vv_slice *view) {
    const vv_owner *item;
    return LAST(view,&item) ? (uintptr_t)item : 0;
}
uintptr_t empty_endpoint(const vv_slice *view) {
    uint64_t n;
    EMPTY(view,&n);
    return n;
}
