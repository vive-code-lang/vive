#include "service-values.h"

void snapshot_cells(const uint64_t *, size_t);

static inline void snapshot_owner(vv_owner *owner) {
    snapshot_cells(owner->data, owner->len);
    vv_owner_drop(owner);
}
#define vv_owner_drop snapshot_owner
