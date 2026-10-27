#define _POSIX_C_SOURCE 200809L
#include <assert.h>
#include <fenv.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <time.h>

typedef bool (*Project)(uint64_t, uint64_t *);
#define PROJECTION(name) extern bool name(uint64_t, uint64_t *)
PROJECTION(vive_number_float); PROJECTION(vive_number_positive); PROJECTION(vive_number_negative);
PROJECTION(rust_float); PROJECTION(rust_positive); PROJECTION(rust_negative);
PROJECTION(candidate_float); PROJECTION(candidate_positive); PROJECTION(candidate_negative);
PROJECTION(rust_positive_direct); PROJECTION(rust_negative_direct);
PROJECTION(cpp_positive_direct); PROJECTION(cpp_negative_direct);

enum { N = 4096, REPS = 32 };
static uint64_t words[3][N], totals[3];
static const Project checked[3][3] = {
    {vive_number_float, rust_float, candidate_float},
    {vive_number_positive, rust_positive, candidate_positive},
    {vive_number_negative, rust_negative, candidate_negative}
};
static const Project direct[2][3] = {
    {vive_number_positive, rust_positive_direct, cpp_positive_direct},
    {vive_number_negative, rust_negative_direct, cpp_negative_direct}
};
static const unsigned orders[6][3] = {
    {0,1,2}, {2,1,0}, {1,2,0}, {0,2,1}, {2,0,1}, {1,0,2}
};

static uint64_t now(void) {
    struct timespec t;
    assert(!clock_gettime(CLOCK_MONOTONIC_RAW, &t));
    return (uint64_t)t.tv_sec * 1000000000 + (uint64_t)t.tv_nsec;
}

static uint64_t sample(Project f, int variant) {
    uint64_t sum = 0, out, start = now();
    for (int rep = 0; rep < REPS; ++rep)
        for (int i = 0; i < N; ++i) {
            assert(f(words[variant][i], &out));
            sum += out;
        }
    uint64_t elapsed = now() - start;
    assert(sum == totals[variant] * REPS);
    return elapsed;
}

int main(void) {
    uint64_t state = 20261026;
    for (int i = 0; i < N; ++i) {
        state = state * UINT64_C(6364136223846793005) + UINT64_C(1442695040888963407);
        words[0][i] = words[1][i] = state;
        words[2][i] = state | (UINT64_C(1) << 63);
    }
    for (int v = 0; v < 3; ++v) {
        for (int i = 0; i < N; ++i) {
            uint64_t gold, observed;
            assert(checked[v][1](words[v][i], &gold));
            totals[v] += gold;
            for (int a = 0; a < 3; ++a) {
                assert(checked[v][a](words[v][i], &observed) && observed == gold);
                if (v) assert(direct[v-1][a](words[v][i], &observed) && observed == gold);
            }
        }
    }
    assert(!fesetround(FE_UPWARD));
    for (int a = 0; a < 3; ++a) {
        uint64_t out = 123;
        assert(!checked[1][a](9007199254740993ULL, &out) && out == 123);
        assert(!checked[2][a](UINT64_MAX, &out) && out == 123);
        assert(checked[0][a](UINT64_C(0x8000000000000000), &out) && out == UINT64_C(0x8000000000000000));
    }
    assert(!fesetround(FE_TONEAREST));
    puts("block,position,variant,controls,arm,calls,elapsed_ns");
    for (int block = -2; block < 24; ++block) {
        for (int j = 0; j < 5; ++j) {
            int kind = (2 * j + block + 5) % 5, v = kind < 3 ? kind : kind - 2;
            const Project *functions = kind < 3 ? checked[v] : direct[v-1];
            const unsigned *order = orders[(block + kind + 6) % 6];
            for (int p = 0; p < 3; ++p) {
                int a = order[p];
                uint64_t elapsed = sample(functions[a], v);
                printf("%d,%d,%d,%s,%s,%d,%llu\n", block, p, v,
                       kind < 3 ? "checked" : "direct_controls", a == 0 ? "parent" : a == 1 ? "rust" : (kind < 3 ? "split" : "cpp_direct"),
                       N * REPS, (unsigned long long)elapsed);
            }
        }
    }
    return 0;
}
