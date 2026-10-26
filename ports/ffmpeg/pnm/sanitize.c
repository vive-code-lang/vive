/* Replay independently verified calls against exact malloc bounds under ASan and UBSan. */
#include "codec.h"
#include <assert.h>
#include <inttypes.h>
#include <sanitizer/asan_interface.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define SENTINEL UINT64_C(0xf00d6e7abac00001)

static uint64_t unpack(const uint8_t *p) {
    uint64_t n = 0;
    for (int i = 7; i >= 0; --i) n = (n << 8) | p[i];
    return n;
}

static uint64_t word(FILE *f) {
    uint8_t p[8];
    assert(fread(p, 1, sizeof(p), f) == sizeof(p));
    return unpack(p);
}

static uint8_t *buffer(size_t size) {
    uint8_t *p = malloc(size ? size : 1);
    assert(p);
    if (!size) __asan_poison_memory_region(p, 1);
    return p;
}

int main(int argc, char **argv) {
    assert(argc == 2);
    FILE *f = fopen(argv[1], "rb");
    assert(f);
    uint64_t cases[3][2] = {{0}};
    int op;
    while ((op = fgetc(f)) != EOF) {
        int valid = fgetc(f);
        assert(op <= 2 && (valid == 0 || valid == 1));
        size_t n = word(f), cap = word(f);
        uint64_t kind = word(f), width = word(f), height = word(f), bits = word(f);
        size_t expected_size = word(f);
        uint8_t *src = buffer(n), *dst = buffer(cap), *expected = buffer(expected_size);
        if (n) assert(fread(src, 1, n, f) == n);
        if (expected_size) assert(fread(expected, 1, expected_size, f) == expected_size);
        if (cap) memset(dst, 0xa5, cap);
        if (op == 0) {
            uint64_t w[6];
            for (size_t i = 0; i < 6; ++i) w[i] = SENTINEL+i;
            assert(vive_pnm_info(src, n, &w[0], &w[1], &w[2], &w[3], &w[4], &w[5]) == valid);
            assert(expected_size == (valid ? sizeof(w) : 0));
            for (size_t i = 0; i < 6; ++i)
                assert(w[i] == (valid ? unpack(expected + 8*i) : SENTINEL+i));
        } else {
            uint64_t written = SENTINEL;
            bool ok = op == 1 ? vive_pnm_decode(src, n, dst, cap, &written) :
                                vive_pnm_encode(src, n, dst, cap, kind, width, height, bits, &written);
            assert(ok == valid);
            assert(written == (valid ? expected_size : SENTINEL));
            if (valid) {
                assert(written <= cap);
                if (expected_size) assert(!memcmp(dst, expected, expected_size));
                for (size_t i = expected_size; i < cap; ++i) assert(dst[i] == 0xa5);
            }
        }
        ++cases[op][valid];
        free(src); free(dst); free(expected);
    }
    assert(!ferror(f));
    fclose(f);
    for (int i = 0; i < 3; ++i)
        printf("%d %" PRIu64 " %" PRIu64 "\n", i, cases[i][0], cases[i][1]);
    return 0;
}
