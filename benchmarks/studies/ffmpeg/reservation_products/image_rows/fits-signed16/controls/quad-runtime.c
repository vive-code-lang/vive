#include "numeric.h"
#include "values.h"

bool fits_quad_nearest_inexact(uint64_t *out) {
    return ff_fits_nearest_inexact(out);
}

void fits_quad_copy_disjoint(uint8_t *dst, const uint8_t *src, size_t length) {
    vv_copy_disjoint(dst, src, length);
}
