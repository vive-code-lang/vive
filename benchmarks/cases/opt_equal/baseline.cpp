// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "multi.hpp"
#include <cstring>

extern "C" bool cpp_opt_equal(const std::uint8_t *a, std::size_t n, const std::uint8_t *b,
                              std::size_t m, std::uint64_t *equal) {
    if (!opt::multi<2, 1>({{{a, n}, {b, m}}}, {equal})) return false;
    *equal = n == m && (n == 0 || std::memcmp(a, b, n) == 0);
    return true;
}
