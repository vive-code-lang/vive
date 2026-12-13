#include "runtime.h"

extern bool transform(uint64_t *, size_t, const uint64_t *, size_t, uint64_t, uint64_t *);

/* Common copied-buffer ABI around the Rust and C++ transforms. Allocation
   order, input copy, failure outputs, digest and cleanup match the Vive source. */
bool vive_transform_frame(const uint64_t *words, size_t size, uint64_t *out) {
    if (!out || (size && !words)) return false;
    struct vive_row rows[4];
    vv_rt_init(rows, 4);
    if (!vv_rt_allocate(&rows[0], size)) return false;
    uint64_t *data = rows[0].v.owner.cells;
    if (size) memcpy(data, words, size * sizeof *data);
    bool ok = false;
    uint64_t digest = 0;
    if (size < 3 || !vv_rt_allocate(&rows[2], data[1])) goto free_input;
    if (!vv_rt_allocate(&rows[3], data[2])) goto free_src;
    if (vv_rt_copy(&rows[2], 0, &rows[0], 3, data[1], true)) {
        uint64_t result[3], *dst = rows[3].v.owner.cells;
        transform(dst, data[2], rows[2].v.owner.cells, data[1], data[0], result);
        digest = (result[1] * 1000003 + result[0]) * 33 ^ result[2];
        for (uint64_t i = 0; i < result[0]; ++i) digest = digest * 33 ^ dst[i];
        ok = true;
    }
    vv_rt_release(&rows[3]);
free_src:
    vv_rt_release(&rows[2]);
free_input:
    vv_rt_release(&rows[0]);
    if (ok) *out = digest;
    return ok;
}
