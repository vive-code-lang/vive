#include "generated.c"
bool lookup(const uint64_t *p, size_t n, uint64_t *out) {
    const vv_span view = { p, n };
    return vv_rt_p_2(&view, out);
}
