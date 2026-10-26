#include <assert.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

bool vive_spec_scalar(uint64_t *);
bool vive_spec_convert(const uint8_t *, size_t, uint8_t *, size_t, uint64_t *);
bool vive_spec_captured_inplace(uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_spec_captured_separate(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_spec_read_pair(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t *);
bool vive_spec_share(uint8_t *, size_t, uint64_t *);

typedef bool layout_map(const uint8_t *, size_t, uint8_t *, size_t, uint64_t *);
layout_map vive_spec_reorder_l_l, vive_spec_reorder_l_b, vive_spec_reorder_b_l, vive_spec_reorder_b_b;

static void layout_family(void) {
    const uint8_t input[] = {1,2,17,255};
    const uint8_t expected[][5] = {{2,2,18,255,9}, {2,2,255,18,9}, {3,1,0,18,9}, {1,3,18,0,9}};
    layout_map *maps[] = {vive_spec_reorder_l_l, vive_spec_reorder_l_b, vive_spec_reorder_b_l, vive_spec_reorder_b_b};
    for (size_t i = 0; i < sizeof maps / sizeof maps[0]; ++i) {
        uint8_t output[] = {9,9,9,9,9};
        uint64_t count = 0;
        assert(maps[i](input, sizeof input, output, sizeof output, &count));
        assert(count == sizeof input && memcmp(output, expected[i], sizeof output) == 0);
    }
}

static void convert(const uint8_t *src, size_t n, size_t cap, const uint8_t *expected,
                    bool ok, uint64_t count) {
    uint8_t dst[3] = {9,9,9};
    uint64_t out = 999;
    assert(vive_spec_convert(src, n, dst, cap, &out) == ok);
    assert(out == (ok ? count : 999));
    assert(memcmp(dst, expected, sizeof dst) == 0);
}

static void inplace(const uint8_t *before, size_t n, const uint8_t *expected, bool ok) {
    uint8_t plane[6];
    memcpy(plane, before, n);
    uint64_t out = 999;
    assert(vive_spec_captured_inplace(plane, n, 2, &out) == ok);
    assert(out == (ok ? n : 999));
    assert(memcmp(plane, expected, n) == 0);
}

int main(void) {
    layout_family();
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

    const uint8_t packed[] = {0,0,1,0,0,4}, mapped[] = {0,0,3,0,0,6};
    const uint8_t stopped[] = {0,0,1,0,0,13}, stopped_prefix[] = {0,0,3,0,0,13};
    const uint8_t aborted[] = {0,0,1,0,0,14}, aborted_prefix[] = {0,0,3,0,0,14};
    const uint8_t wide24[] = {255,255,255}, incomplete[] = {0,0,1,9};
    inplace(packed, sizeof packed, mapped, true);
    inplace(stopped, sizeof stopped, stopped_prefix, false);
    inplace(aborted, sizeof aborted, aborted_prefix, false);
    inplace(wide24, sizeof wide24, wide24, false);
    inplace(incomplete, sizeof incomplete, incomplete, false);
    assert(vive_spec_captured_inplace(NULL, 0, 2, &out) && out == 0);
    uint8_t little[] = {1,0,0,4,0,0}, separate[] = {9,9,9,9,9,9,9};
    const uint8_t separate_expected[] = {0,0,3,0,0,6,9};
    assert(vive_spec_captured_separate(little, 6, separate, 7, 2, &out) && out == 6);
    assert(memcmp(separate, separate_expected, 7) == 0);
    memset(separate, 9, sizeof separate); out = 999;
    assert(!vive_spec_captured_separate(little, 6, separate, 3, 2, &out) && out == 999);
    const uint8_t separate_untouched[] = {9,9,9,9,9,9,9};
    assert(memcmp(separate, separate_untouched, 7) == 0);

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
    puts("native: scalar, 15 map, 4 layout-family, 2 reborrow and 4 host admission cases passed");
}
