#include "vive_core.h"

extern bool vw_start(uint64_t, uint64_t *);
extern bool vw_cancel(uint64_t);
extern bool vw_join(uint64_t, uint64_t *, uint64_t *);

bool vive_read_jobs(uint64_t first, uint64_t second, uint64_t *kind, uint64_t *value,
                    uint64_t *other_kind, uint64_t *other_value) {
    if (!vv_byte_range_valid(kind, sizeof *kind) ||
        vv_byte_ranges_overlap(kind, sizeof *kind, value, sizeof *value) ||
        vv_byte_ranges_overlap(kind, sizeof *kind, other_kind, sizeof *other_kind) ||
        vv_byte_ranges_overlap(kind, sizeof *kind, other_value, sizeof *other_value) ||
        !vv_byte_range_valid(value, sizeof *value) ||
        vv_byte_ranges_overlap(value, sizeof *value, other_kind, sizeof *other_kind) ||
        vv_byte_ranges_overlap(value, sizeof *value, other_value, sizeof *other_value) ||
        !vv_byte_range_valid(other_kind, sizeof *other_kind) ||
        vv_byte_ranges_overlap(other_kind, sizeof *other_kind, other_value, sizeof *other_value) ||
        !vv_byte_range_valid(other_value, sizeof *other_value)) return false;

    uint64_t a, b, ak, av, bk, bv;
    if (!vw_start(first, &a)) return false;
    if (!vw_start(second, &b)) {
        vw_cancel(a);
        vw_join(a, &ak, &av);
        return false;
    }
    vw_cancel(a);
    if (!vw_join(a, &ak, &av)) {
        vw_join(b, &bk, &bv);
        return false;
    }
    if (!vw_join(b, &bk, &bv)) return false;
    *kind = ak;
    *value = av;
    *other_kind = bk;
    *other_value = bv;
    return true;
}
