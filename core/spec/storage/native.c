#include <assert.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

bool vive_spec_scalar(uint64_t *);
bool vive_spec_convert(const uint8_t *, size_t, uint8_t *, size_t, uint64_t *);
bool vive_spec_read_pair(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t *);
bool vive_spec_share(uint8_t *, size_t, uint64_t *);

static void convert(const uint8_t *src, size_t n, size_t cap, const uint8_t *expected,
                    bool ok, uint64_t count) {
    uint8_t dst[3] = {9,9,9};
    uint64_t out = 999;
    assert(vive_spec_convert(src, n, dst, cap, &out) == ok);
    assert(out == (ok ? count : 999));
    assert(memcmp(dst, expected, sizeof dst) == 0);
}

int main(void) {
    uint64_t out = 999;
    assert(vive_spec_scalar(&out) && out == 44);
    uint8_t good[] = {0,1,0,4}, refused[] = {0,1,0,13}, fault[] = {0,1,0,14}, wide[] = {0,1,1,0};
    const uint8_t written[] = {2,5,9}, prefix[] = {2,9,9}, untouched[] = {9,9,9};
    convert(good, 4, 3, written, true, 2);
    convert(refused, 4, 3, prefix, false, 0);
    convert(fault, 4, 3, prefix, false, 0);
    convert(wide, 4, 3, prefix, false, 0);
    convert(good, 1, 2, untouched, false, 0);
    convert(good, 4, 1, untouched, false, 0);
    assert(vive_spec_convert(NULL, 0, NULL, 0, &out) && out == 0);

    uint8_t lent[] = {3,4,1};
    assert(vive_spec_share(lent, 2, &out) && out == 7 && lent[0] == 7 && lent[1] == 4);
    lent[0] = 250; lent[1] = 7; out = 999;
    assert(!vive_spec_share(lent, 2, &out) && out == 999 && lent[0] == 250 && lent[1] == 7);
    assert(vive_spec_read_pair(lent, 2, lent + 1, 2, &out) && out == 251);

    out = 999;
    const uint8_t original[] = {0,1,0,4};
    assert(!vive_spec_convert(good, 4, good + 1, 2, &out));
    assert(out == 999 && memcmp(good, original, 4) == 0);
    assert(!vive_spec_convert(NULL, 2, good, 2, &out) && out == 999);
    uint64_t storage = 0;
    assert(!vive_spec_convert(good, 4, (uint8_t *)&storage, 2, &storage));
    assert(storage == 0 && memcmp(good, original, 4) == 0);
    puts("native: scalar, 7 map, 2 reborrow and 4 host admission cases passed");
}
