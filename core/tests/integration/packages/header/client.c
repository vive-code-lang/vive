#include "exports.h"
#include <assert.h>

int main(void) {
    uint8_t key = 1;
    uint64_t out = 91;
    assert(!vive_lookup(NULL, 0, 0, &out) && out == 91);
    assert(vive_missing(NULL, 0, &out) && out == 1);
    assert(!vive_lookup(&key, 1, 0, &out) && out == 1);
    key = 2;
    assert(!(vive_lookup)(&key, 1, 2, &out) && out == 1);
    assert(vive_reset(&key, 1) && key == 0);
    assert(vive_lookup(&key, 1, 0, &out) && out == 0);
}
