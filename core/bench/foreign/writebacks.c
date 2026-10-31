#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include "vive_recorded_outputs.providers.h"

bool vf_sample(uint64_t left, uint64_t right, uint64_t *kept) {
    assert(left == right);
    *kept = 90 + left;
    return left != 0;
}

bool vf_choose(uint64_t mode, uint64_t *first, uint64_t kept, uint64_t *second,
               uint64_t *common, uint64_t *unused) {
    assert(kept == 91);
    *first = 11;
    *second = 23;
    *common = 37 + mode;
    *unused = 49;
    return mode != 0;
}

bool vf_measure(uint64_t mode, struct vv_foreign_vf_measure_out1 *row, uint64_t *detail) {
    row->out_first = 11;
    if (mode != 1) {
        *detail = 23;
        return false;
    }
    row->out_second = 37;
    return true;
}

extern bool vive_recorded_outputs(uint64_t mode, uint64_t *result);
extern bool vive_ordinary_outputs(uint64_t mode, uint64_t *result, uint64_t *common);

int main(void) {
    uint64_t result, common;
    assert(vive_recorded_outputs(1, &result) && result == 48);
    assert(vive_recorded_outputs(0, &result) && result == 23);
    assert(!vive_recorded_outputs(2, &result) && result == 23);
    assert(vive_ordinary_outputs(0, &result, &common) && result == 23 && common == 37);
    assert(vive_ordinary_outputs(1, &result, &common) && result == 11 && common == 38);
}
