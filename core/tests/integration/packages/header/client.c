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
    const uint64_t payload = UINT64_C(0xfff8000000000035);
    assert(vive_echo(payload, &out) && out == payload);
    assert((vive_echo)(UINT64_C(1) << 63, &out) && out == (UINT64_C(1) << 63));
    const uint8_t src[] = {2, 67, 68};
    uint8_t dst[2] = {0, 0};
    int32_t status;
    uint64_t written, used;
    assert(vive_unpack(dst, 1, src, 3, &status, &written, &used));
    assert(status == -1 && written == 1 && used == 2 && dst[0] == 67 && !dst[1]);
    assert((vive_unpack)(dst, 2, src, 3, &status, &written, &used));
    assert(!status && written == 2 && used == 3 && dst[1] == 68);
}
