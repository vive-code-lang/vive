#include "values.h"
bool vive_vector_link_layout(const uint8_t* p, size_t n, uint64_t* out) {
    if (!vv_byte_range_valid(out,sizeof *out) || !vv_byte_range_valid(p,n) || vv_byte_ranges_overlap(p,n,out,sizeof *out)) return false;
    *out = n != 0 && n % 12 == 0;
    return true;
}
