// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <array>
#include <cstdint>
#include <memory>
#include <new>

constexpr unsigned lanes = 128, rounds = 64;
struct Row {
    uint64_t count;
    std::array<uint64_t, lanes> weights;
};

extern "C" bool cpp_slot_restore(uint64_t n, uint64_t mask, uint64_t seed, uint64_t *out) {
    std::unique_ptr<Row[]> table(new (std::nothrow) Row[n]{});
    if (!table) return false;
    auto lane = seed % lanes;
    for (uint64_t i = 0; i < n; ++i) table[i].weights[lane] = seed + i;
    for (unsigned r = 0; r < rounds; ++r) {
        for (uint64_t i = 0; i < n; ++i) {
            auto j = i ^ mask;
            if (j == i || j >= n) return false;
            table[i].count += table[j].count + table[j].weights[lane];
        }
    }
    uint64_t sum = 0;
    for (uint64_t i = 0; i < n; ++i) sum = 31 * sum + table[i].count;
    *out = sum;
    return true;
}
