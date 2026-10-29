#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "views.h"

static const uint8_t *expected_a;
static const uint8_t *expected_b;
static size_t expected_n, expected_m;
static unsigned calls, checks;

static uint64_t fold(const uint8_t *input, size_t len) {
    uint64_t x = len;
    for (size_t i = 0; i < len; ++i) x = 257 * x + input[i];
    return x;
}

bool ff_read_bytes(const uint8_t *input, size_t len, uint64_t mode, uint64_t *out) {
    assert(input == expected_a && len == expected_n);
    calls++;
    *out = fold(input, len);
    return !mode;
}

bool ff_read_pair(const uint8_t *a, size_t len, const uint8_t *b, size_t size, uint64_t *out) {
    assert(a == expected_a && len == expected_n && b == expected_b && size == expected_m);
    calls++;
    *out = fold(a, len) + fold(b, size);
    return true;
}

bool ff_split_report(const uint8_t *a, size_t len, uint64_t mode, uint64_t *good, uint64_t *bad) {
    assert(a == expected_a && len == expected_n);
    calls++;
    *good = 11;
    *bad = 22;
    return !mode;
}

int main(void) {
    uint8_t data[64];
    uint8_t original[64];
    for (unsigned i = 0; i < sizeof data; ++i) data[i] = (uint8_t)(7 + i * 3);
    memcpy(original, data, sizeof data);
    const uint64_t sentinel = UINT64_C(0xabcd4321);
    const size_t starts[] = {0, 1, 3, 7, 31, 33, 63, 64, SIZE_MAX};
    const size_t lengths[] = {0, 1, 2, 7, 31, 33, 34, 35, 64, SIZE_MAX};
    for (size_t backing = 0; backing <= sizeof data; ++backing) {
        const unsigned before = calls;
        expected_a = data;
        expected_n = backing;
        for (unsigned mode = 0; mode < 2; ++mode) {
            uint64_t out = sentinel;
            assert(vive_direct(data, backing, mode, &out) == !mode);
            assert(out == (mode ? sentinel : fold(data, backing)));
            out = sentinel;
            assert(vive_reported(data, backing, mode, &out));
            assert(out == (mode ? 22 : 11));
            checks += 2;
        }
        assert(calls == before + 4);
        for (size_t i = 0; i < sizeof starts / sizeof *starts; i++)
        for (size_t j = 0; j < sizeof lengths / sizeof *lengths; j++) {
            size_t first = starts[i], n = lengths[j];
            const bool valid = first <= backing && n <= backing-first;
            expected_a = valid && n ? data + first : data;
            expected_n = n;
            for (unsigned mode = 0; mode < 2; ++mode) {
                uint64_t out = sentinel;
                unsigned k = calls;
                assert(vive_window(data, backing, first, n, mode, &out) == (valid && !mode));
                assert(calls == k + valid && out == (valid && !mode ? fold(expected_a,n) : sentinel));
                out = sentinel;
                assert(vive_reborrow(data, backing, first, n, mode, &out) == (valid && !mode));
                assert(calls == k + 2*valid && out == (valid && !mode ? fold(expected_a,n) : sentinel));
                checks += 2;
            }
            expected_a = valid && n >= 3 ? data + first + 1 : data;
            expected_n = 2;
            uint64_t out = sentinel;
            unsigned k = calls;
            const bool enough = valid && n >= 3;
            assert(vive_nested(data, backing, first, n, 0, &out) == enough);
            assert(calls == k + enough && out == (enough ? fold(expected_a,2) : sentinel));
            checks++;
        }
        expected_a=data+1; expected_n=3; expected_b=data+2; expected_m=2;
        uint64_t out=sentinel;
        unsigned k=calls;
        assert(vive_overlapping(data,backing,&out) == (backing>=4));
        assert(calls==k+(backing>=4) && out==(backing>=4?fold(data+1,3)+fold(data+2,2):sentinel));
        checks++;
    }
    uint64_t out=sentinel;
    expected_a=NULL; expected_n=0;
    assert(vive_direct(NULL,0,0,&out) && out==0);
    unsigned k=calls; out=sentinel;
    assert(!vive_direct(NULL,1,0,&out) && calls==k && out==sentinel);
    assert(!vive_direct((const uint8_t *)&out,sizeof out,0,&out) && calls==k && out==sentinel);
    assert(!vive_direct(data,sizeof data,0,NULL) && calls==k);
    assert(!memcmp(data,original,sizeof data));
    checks+=4;
    printf("%u checked calls, %u provider calls\n",checks,calls);
}
