/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "ieee.h"
#include <assert.h>
#include <errno.h>
#include <fenv.h>
#include <pthread.h>
#include <stddef.h>
#include <stdio.h>

bool vive_after_callback(uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_import_after_write(uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_point(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);

static _Thread_local unsigned callbacks;

typedef bool row(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t);
extern row vive_row_add, vive_row_sub, vive_row_mul, vive_row_div;

static uint32_t result_class(const uint8_t *p) {
    uint32_t bits = p[0] | (uint32_t)p[1]<<8 | (uint32_t)p[2]<<16 | (uint32_t)p[3]<<24;
    return (bits & 0x7fc00000u) == 0x7fc00000u ? 0x7fc00000u : bits;
}

/* A single-element call executes the checked scalar tail. Compare it with
   full groups, including simultaneous exceptions and a final short read. */
static void binary_rows(void) {
    row *ops[] = {vive_row_add, vive_row_sub, vive_row_mul, vive_row_div};
    const uint32_t edge[] = {0, 0x80000000, 1, 0x007fffff, 0x00800000, 0x33800000,
        0x3f800001, 0x40400000, 0x7f7fffff, 0x7f800000, 0xff800000, 0x7f800123, 0xffc00456};
    enum { N = sizeof(edge)/sizeof(*edge), L = 33 };
    uint8_t x[L][4], y[L][4], single[L][4], packed[L+1][4];
    for (unsigned k = 0; k < sizeof(ops)/sizeof(*ops); ++k) {
        for (unsigned pair = 0; pair < N*N + N; ++pair) {
            for (unsigned i = 0; i < L; ++i) {
                unsigned index = pair < N*N ? pair : pair + 17*i;
                for (unsigned j = 0; j < 4; ++j) {
                    x[i][j] = edge[index % N] >> (8*j);
                    y[i][j] = edge[(index / N) % N] >> (8*j);
                }
            }
            memset(packed, 42, sizeof(packed));
            fenv_t start;
            feholdexcept(&start);
            if (pair >= N*N) feraiseexcept(FE_DIVBYZERO);
            vv_ieee_status initial = vv_ieee_status_read();
            errno = 79;
            for (unsigned i = 0; i < L; ++i)
                assert(ops[k](x[i], 4, y[i], 4, single[i], 4, 1));
            vv_ieee_status status = vv_ieee_status_read();
            assert(errno == 79);
            vv_ieee_status_restore(initial);
            errno = 79;
            assert(!ops[k](*x, sizeof(x), *y, sizeof(y), *packed, sizeof(packed), L+1));
            assert(errno == 79 && vv_ieee_status_read() == status);
            fesetenv(&start);
            for (unsigned i = 0; i < L; ++i)
                assert(result_class(single[i]) == result_class(packed[i]));
            assert(result_class(packed[L]) == 0x2a2a2a2a);
        }
    }
}

static void flush_subnormals(void) {
#if defined(__x86_64__)
    _mm_setcsr(_mm_getcsr() | 0x8040u);
#elif defined(__aarch64__)
    vv_ieee_restore(vv_ieee_save() | (UINT64_C(1) << 24));
#endif
}

bool vv_test_environment(uint64_t mode) {
    ++callbacks;
    assert(!fesetround(FE_UPWARD));
    flush_subnormals();
#if defined(__riscv) && defined(__riscv_flen) && __riscv_flen >= 64
    assert(!feraiseexcept(FE_INVALID));
#endif
    return mode != 0;
}

static void raw_transport(void) {
    uint64_t signal = UINT64_C(0xfff0000000000001), out = 17;
    uint8_t input[8], copied[8] = {0};
    for (unsigned i = 0; i < 8; ++i) input[i] = signal >> (8 * i);
    assert(vive_point(input, sizeof input, copied, sizeof copied, 0, 8, 0, &out));
    assert(out == signal && !memcmp(input, copied, sizeof input));
    assert(!vive_point(input, sizeof input, input + 1, 7, 0, 4, 0, &out));
    assert(!memcmp(input, copied, sizeof input) && out == signal);
    assert(!vive_import_after_write(copied, sizeof copied, UINT64_C(1) << 32, &out));
    assert(copied[0] == 42 && out == signal);
}

static void *check_thread(void *argument) {
    const uintptr_t mode = (uintptr_t)argument;
    fenv_t saved;
    assert(!fegetenv(&saved));
#if defined(__riscv) && defined(__riscv_flen) && __riscv_flen >= 64
    vv_ieee_restore(mode);
    vv_ieee_status_restore(FE_DIVBYZERO);
#else
    if (mode == 1) assert(!fesetround(FE_UPWARD));
    if (mode == 2) flush_subnormals();
#if defined(__linux__) && defined(__x86_64__)
    if (mode == 3) feenableexcept(FE_INVALID);
#endif
#endif
    raw_transport();
    for (unsigned success = 0; success < 2; ++success) {
        uint8_t bytes[2] = {7, 11};
        uint64_t out = 123;
        bool ok = vive_after_callback(bytes, 2, success, UINT64_C(9007199254740993), &out);
        if (mode == 0) {
            assert(ok && bytes[0] == 42 && bytes[1] == (success ? 1 : 2));
            assert(out == UINT64_C(0x4340000000000000));
            assert(callbacks == success + 1 && vv_ieee_admitted());
        } else {
            assert(!ok && out == 123 && bytes[0] == 7 && bytes[1] == 11);
            assert(!callbacks && !vv_ieee_admitted());
        }
#if defined(__riscv) && defined(__riscv_flen) && __riscv_flen >= 64
        assert(vv_ieee_save() == mode);
        unsigned flags = vv_ieee_status_read();
        assert(flags & FE_DIVBYZERO);
        if (mode == 0)
            assert(flags & FE_INVALID);
        else
            assert(flags == FE_DIVBYZERO);
#endif
    }
    assert(!fesetenv(&saved));
    return NULL;
}

int main(void) {
    binary_rows();
    unsigned count = 3;
#if defined(__linux__) && defined(__x86_64__)
    count = 4;
#elif defined(__riscv) && defined(__riscv_flen) && __riscv_flen >= 64
    /* Exercise every FRM encoding, including RMM and reserved encodings. */
    count = 8;
#endif
    pthread_t threads[8];
    for (uintptr_t i = 0; i < count; ++i)
        assert(!pthread_create(&threads[i], NULL, check_thread, (void *)i));
    for (unsigned i = 0; i < count; ++i) assert(!pthread_join(threads[i], NULL));
    printf("%u native thread environments passed both callback exits and raw transport\n", count);
}
