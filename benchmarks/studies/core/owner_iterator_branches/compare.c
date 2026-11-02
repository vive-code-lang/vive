#include <inttypes.h>
#include <stdio.h>
#include "unit.c"

int main(void) {
    unsigned witnesses = 0;
    for (size_t nl = 0; nl <= 4; ++nl) for (size_t nr = 0; nr <= 4; ++nr) {
        for (unsigned ml = 0; ml < 16; ++ml) for (unsigned mr = 0; mr < 16; ++mr) {
            uint64_t left[4], right[4];
            for (unsigned i = 0; i < 4; ++i) {
                left[i] = (ml >> i) & 1;
                right[i] = (mr >> i) & 1;
            }
            vv_owner a = {.data = left, .len = nl}, b = {.data = right, .len = nr};
            vv_ref_5 pa = &a, pb = &b;
            uint64_t expected = nl < nr ? 0 : nl > nr ? 2 : 1;
            for (size_t i = 0; i < nl && i < nr; ++i) {
                if (left[i] != right[i]) {
                    expected = left[i] < right[i] ? 0 : 2;
                    break;
                }
            }
            uint64_t actual;
            if (!vv_p_2(&pa, &pb, &actual) || actual != expected) return 1;
            ++witnesses;
        }
    }
    printf("%u\n", witnesses);
    return 0;
}
