// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "view.hpp"

extern "C" bool cpp_opt_xor(const std::uint8_t *src, std::size_t n, std::uint8_t *dst, std::size_t m,
                            std::uint64_t mask, std::uint64_t *written) {
    if (!opt::admitted(src, n, written) || !opt::admitted(dst, m, written) || !opt::disjoint(src, n, dst, m)) return false;
    if (n > m || n % 3 || (n && mask > 0xffffff)) return false;
    for (std::size_t i = 0; i < n; i += 3) {
        dst[i] = src[i + 2] ^ static_cast<std::uint8_t>(mask);
        dst[i + 1] = src[i + 1] ^ static_cast<std::uint8_t>(mask >> 8);
        dst[i + 2] = src[i] ^ static_cast<std::uint8_t>(mask >> 16);
    }
    *written = n;
    return true;
}
