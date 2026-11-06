/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _POSIX_C_SOURCE 200809L
#include "vive_frame.h"
#include <inttypes.h>
#include <stdio.h>
#include <time.h>

bool vive_fresh(const uint64_t *, size_t, uint64_t *);
bool vive_workspace(vv_word_workspace *, const uint64_t *, size_t, uint64_t *);
bool cpp_db_ordering(const uint64_t *, size_t, uint64_t *);
bool rust_db_ordering(const uint64_t *, size_t, uint64_t *);
bool cpp_ordering_words(const uint64_t *, size_t, uint64_t *);
bool rust_ordering_words(const uint64_t *, size_t, uint64_t *);

typedef bool (*operation)(vv_word_workspace *, const uint64_t *, size_t, uint64_t *);
#define FRESH(wrapper, name) \
    static bool wrapper(vv_word_workspace *w, const uint64_t *data, size_t n, uint64_t *out) { \
        return name(data, n, out); \
    }
#define REUSED(name) \
    static bool name##_reused(vv_word_workspace *w, const uint64_t *data, size_t n, uint64_t *out) { \
        vv_owner copy; \
        return vv_workspace_snapshot(&copy, w, data, n) && name(copy.data, n, out); \
    }
FRESH(vive_call, vive_fresh)
FRESH(cpp_call, cpp_db_ordering)
FRESH(rust_call, rust_db_ordering)
REUSED(cpp_ordering_words)
REUSED(rust_ordering_words)

static uint64_t now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return UINT64_C(1000000000) * t.tv_sec + t.tv_nsec;
}

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    size_t samples = strtoull(argv[1], NULL, 10), calls = strtoull(argv[2], NULL, 10);
    operation arms[] = {vive_call, cpp_call, rust_call,
                        vive_workspace, cpp_ordering_words_reused, rust_ordering_words_reused};
    const size_t widths[] = {2, 3, 16, 64};
    for (size_t shape = 0; shape < sizeof widths / sizeof *widths; ++shape) {
        size_t n = widths[shape], count = 2 + 5*n;
        uint64_t rows[4][count];
        for (size_t k = 0; k < 4; ++k) {
            uint64_t *v = rows[k];
            v[0] = v[1] = n;
            for (size_t i = 0; i < n; ++i) {
                size_t a = 2 + 3*i, b = 2 + 3*n + 2*i;
                v[a] = 1; v[a+1] = v[b] = i;
                v[b+1] = i % 2; v[a+2] = v[b+1] ^ (k == 1);
            }
        }
        rows[2][3] = rows[3][3+3*(n-1)] = UINT64_MAX;
        vv_word_workspace work[6] = {0};
        for (size_t r = 0; r < samples; ++r) {
            for (size_t j = 0; j < 6; ++j) {
                size_t a = (r + j) % 6;
                operation f = arms[a];
                uint64_t result, sum = 0;
                for (size_t k = 0; k < 4; ++k) {
                    if (!f(&work[a], rows[k], count, &result) || result != (k == 0 ? 1 : k == 1 ? 2 : 0)) return 1;
                }
                uint64_t start = now();
                for (size_t k = 0; k < calls; ++k) {
                    if (!f(&work[a], rows[k % 4], count, &result)) return 1;
                    sum += result;
                }
                uint64_t elapsed = now() - start;
                if (sum != calls/4*3 + (calls%4 > 0) + 2*(calls%4 > 1)) return 1;
                printf("%zu,%zu,%zu,%" PRIu64 "\n", n, a, r, elapsed);
            }
        }
        for (size_t a = 0; a < 6; ++a) vv_word_workspace_dispose(&work[a]);
    }
}

