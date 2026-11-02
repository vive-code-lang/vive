// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#pragma once
#include <cstddef>
#include <cstdint>

namespace byte_abi {
inline bool valid(const void *data, std::size_t length) {
    return !length || (data && length - 1 <= UINTPTR_MAX - reinterpret_cast<std::uintptr_t>(data));
}

inline bool disjoint(const void *left, std::size_t n, const void *right, std::size_t m) {
    if (!n || !m) return true;
    const auto a = reinterpret_cast<std::uintptr_t>(left), b = reinterpret_cast<std::uintptr_t>(right);
    return a + (n - 1) < b || b + (m - 1) < a;
}

inline bool with_result(const void *data, std::size_t len, std::uint64_t *result) {
    return valid(data, len) && valid(result, sizeof *result) && disjoint(data, len, result, sizeof *result);
}
} // namespace byte_abi
