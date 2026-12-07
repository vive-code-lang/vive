// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "pair.hpp"
#include <algorithm>
#include <vector>

extern "C" bool cpp_std_vector_fill(uint64_t count, uint64_t fresh,
                                    const Span *spans, size_t n, Pair *seen, size_t m) {
    std::vector<Pair> row(2 * count, Pair{1, 3});
    for (size_t i = 0; i < n; ++i) {
        const auto [start, pick, value] = spans[i];
        if (start > count) return false;
        if (fresh) {
            row.resize(start);
            row.resize(start + count, value);
        } else {
            std::fill_n(row.begin() + start, count, value);
        }
        if (pick >= row.size() || i >= m) return false;
        seen[i] = row[pick];
    }
    return true;
}
