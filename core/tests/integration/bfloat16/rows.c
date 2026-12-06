// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

bool vive_widen(uint8_t *, size_t, const uint8_t *, size_t);
bool vive_narrow(uint8_t *, size_t, const uint8_t *, size_t);
bool vive_finite(uint8_t *, size_t, const uint8_t *, size_t);
bool vive_canon(uint8_t *, size_t, const uint8_t *, size_t);
bool vive_narrow_word(uint64_t, uint64_t *);
bool vive_flush_word(uint64_t, uint64_t *);
bool vive_flush(uint8_t *, size_t, const uint8_t *, size_t);
bool vive_native_flush(uint8_t *, size_t, const uint8_t *, size_t);
bool vive_widen_flush(uint8_t *, size_t, const uint8_t *, size_t);
bool vive_box(uint8_t *, size_t, const uint8_t *, size_t, uint64_t);
bool vive_box_inplace(uint8_t *, size_t, uint64_t);
bool vive_select(uint8_t *, size_t, const uint8_t *, size_t, uint64_t);
bool vive_select_inplace(uint8_t *, size_t, uint64_t);
bool vive_join(uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
               uint64_t, uint64_t);
bool vive_split(uint8_t *, size_t, const uint8_t *, size_t, uint64_t);

int main(int argc, char **argv) {
    // Split at an odd index so the scalar tails see exceptional encodings too.
    enum { n = 65536, split = 32767 };
    static uint8_t small[2*n], wide[4*n], expected[2*n], out[4*n];
    for (unsigned i = 0; i < n; ++i) {
        small[2*i] = i;
        small[2*i+1] = i >> 8;
    }
    assert(vive_widen(wide, 4*split, small, 2*split));
    assert(vive_widen(wide+4*split, 4*(n-split), small+2*split, 2*(n-split)));
    for (unsigned i = 0; i < n; ++i) {
        assert(wide[4*i] == 0 && wide[4*i+1] == 0);
        assert(memcmp(wide+4*i+2, small+2*i, 2) == 0);
    }
    assert(vive_canon(wide, 4*split, small, 2*split));
    assert(vive_canon(wide+4*split, 4*(n-split), small+2*split, 2*(n-split)));
    for (unsigned i = 0; i < n; ++i) {
        bool nan = (i & 0x7f80) == 0x7f80 && (i & 127);
        unsigned want = nan ? 0x7fc0 : i;
        assert(wide[4*i] == 0 && wide[4*i+1] == 0);
        assert(wide[4*i+2] == (want & 255) && wide[4*i+3] == (want >> 8));
    }
    assert(vive_widen_flush(wide, sizeof wide, small, sizeof small));
    for (unsigned i = 0; i < n; ++i) {
        unsigned want = (i & 0x7fff) > 0x7f80 ? 0x7fc0 : i;
        if (!(i & 0x7f80)) want &= 0x8000;
        assert(wide[4*i] == 0 && wide[4*i+1] == 0);
        assert(wide[4*i+2] == (want & 255) && wide[4*i+3] == (want >> 8));
    }
    for (unsigned side = 0; side < 2; ++side) {
        assert(vive_select(out, 2*n, small, 2*n, side));
        for (unsigned i = 0; i < n/2; ++i)
            assert(memcmp(out + 4*i, wide + 4*(2*i + side), 4) == 0);
        memcpy(out, small, 2*n);
        assert(vive_select_inplace(out, 2*n, side));
        for (unsigned i = 0; i < n/2; ++i)
            assert(memcmp(out + 4*i, wide + 4*(2*i + side), 4) == 0);
    }
    // One pair per row exercises the checked split. Larger rows fill vector groups.
    const unsigned columns[] = {1, 32};
    for (unsigned j = 0; j < 2; ++j) {
        unsigned m = columns[j];
        assert(vive_split(out, 4*n, small, 2*n, m));
        for (unsigned i = 0; i < n; ++i) {
            unsigned row = i / (2*m);
            unsigned pos = (row*2 + (i & 1))*m + (i/2) % m;
            assert(memcmp(out + 4*pos, wide + 4*i, 4) == 0);
        }
    }
    assert(!vive_split(out, 4*n, small, 2*n, 3));
    assert(!vive_select_inplace(out, 4*n, 2));
    const unsigned boundaries[] = {0, 1, 32767, 32768, 32769, 65535};
    bool exhaustive = argc == 2 && strcmp(argv[1], "--exhaustive") == 0;
    unsigned rows = exhaustive ? n : sizeof boundaries / sizeof *boundaries;
    for (unsigned row = 0; row < rows; ++row) {
        unsigned low = exhaustive ? row : boundaries[row];
        for (unsigned high = 0; high < n; ++high) {
            wide[4*high] = low;
            wide[4*high+1] = low >> 8;
            wide[4*high+2] = high;
            wide[4*high+3] = high >> 8;
            bool nan = (high & 0x7f80) == 0x7f80 && ((high & 127) || low);
            bool up = low > 32768 || (low == 32768 && high % 2);
            unsigned want = nan ? 0x7fc0 : high + up;
            if (low == 32768) {
                uint64_t bits = UINT64_C(0xffffffff00000000) | (high << 16) | low;
                uint64_t result;
                assert(vive_narrow_word(bits, &result) && result == want);
                unsigned flush = (high & 0x7f80) ? want : high & 0x8000;
                assert(vive_flush_word(bits, &result) && result == flush);
            }
            expected[2*high] = want;
            expected[2*high+1] = want >> 8;
        }
        assert(vive_narrow(small, 2*split, wide, 4*split));
        assert(vive_narrow(small+2*split, 2*(n-split), wide+4*split, 4*(n-split)));
        assert(memcmp(small, expected, sizeof small) == 0);
        // The rounded reference values are ordered by magnitude within each sign.
        for (unsigned sign = 0; sign < n; sign += n/2) {
            unsigned end = sign + n/2;
            while ((expected[2*end-1] & 127) == 127 && (expected[2*end-2] & 128)) {
                --end;
                assert(!vive_finite(small, 2, wide + 4*end, 4));
            }
            unsigned count = end - sign;
            assert(vive_finite(small, 2*count, wide + 4*sign, 4*count));
            assert(memcmp(small, expected + 2*sign, 2*count) == 0);
            assert(!vive_finite(small, 2*(count+1), wide + 4*sign, 4*(count+1)));
        }
        // Replace the expectations for zero and subnormal inputs only.
        for (unsigned i = 0; i < 128; ++i) {
            expected[2*i] = expected[2*i+1] = 0;
            expected[n+2*i] = 0;
            expected[n+2*i+1] = 128;
        }
        assert(vive_flush(small, 2*n, wide, 4*n));
        assert(memcmp(small, expected, sizeof small) == 0);
        assert(vive_native_flush(small, 2*n, wide, 4*n));
        assert(memcmp(small, expected, sizeof small) == 0);
        if (!exhaustive || low == 32768) {
            assert(vive_box(out, 4*n, wide, 4*n, 0xbeef));
            for (unsigned i = 0; i < n; ++i) {
                assert(memcmp(out + 4*i, expected + 2*i, 2) == 0);
                assert(out[4*i+2] == 0xef && out[4*i+3] == 0xbe);
            }
            // The two planes share storage and a pitch with padding between rows.
            for (unsigned j = 0; j < 2; ++j) {
                unsigned m = columns[j], pitch = 2*m + 1;
                unsigned count = (n / pitch)*m;
                assert(vive_join(out, 4*count, wide, 4*n, wide+4*m, 4*(n-m), m, 4*pitch));
                for (unsigned i = 0; i < count; ++i) {
                    unsigned at = (i/m)*pitch + i%m;
                    assert(memcmp(out + 4*i, expected + 2*at, 2) == 0);
                    assert(memcmp(out + 4*i+2, expected + 2*(at+m), 2) == 0);
                }
            }
            assert(!vive_join(out, 4*n, wide, 4*n, wide, 4*n, 32, UINT64_MAX));
            assert(vive_box_inplace(wide, 4*n, 0x1234));
            for (unsigned i = 0; i < n; ++i) {
                assert(memcmp(wide + 4*i, expected + 2*i, 2) == 0);
                assert(wide[4*i+2] == 0x34 && wide[4*i+3] == 0x12);
            }
        }
    }
    printf("65536 raw and 65536 canonical BF16 widenings and %llu binary32 roundings passed\n",
           (unsigned long long)rows * n);
}
