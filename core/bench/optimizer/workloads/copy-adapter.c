#include "runtime.h"

extern bool prefix_digest(uint64_t *, size_t, uint64_t *);

/* Match the public Vive export's six-slot frame and private owning copy. */
bool vive_prefix(const uint64_t *input, size_t len, uint64_t *result) {
    if (!result || (len && !input)) return false;
    struct vive_row rows[6];
    vv_rt_init(rows, 6);
    if (!vv_rt_allocate(rows, len)) return false;
    if (len) memcpy(rows[0].v.owner.cells, input, len * sizeof *input);
    uint64_t word;
    bool ok = prefix_digest(rows[0].v.owner.cells, len, &word);
    vv_rt_release(rows);
    vv_rt_dispose(rows, 6);
    if (ok) *result = word;
    return ok;
}
