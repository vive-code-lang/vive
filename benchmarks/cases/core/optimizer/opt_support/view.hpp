// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#pragma once
#include <cstddef>
#include <cstdint>

namespace opt {
inline bool valid(const void *ptr, std::size_t n) {
    return !n || (ptr && n-1 <= UINTPTR_MAX - reinterpret_cast<std::uintptr_t>(ptr));
}
inline bool disjoint(const void *a, std::size_t n, const void *b, std::size_t m) {
    const auto x = reinterpret_cast<std::uintptr_t>(a), y = reinterpret_cast<std::uintptr_t>(b);
    return !n || !m || (x <= y ? y-x >= n : x-y >= m);
}
inline bool admitted(const void *p, std::size_t n, const std::uint64_t *out) {
    return valid(p,n) && valid(out,sizeof(*out)) && disjoint(p,n,out,sizeof(*out));
}
}
