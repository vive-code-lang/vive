// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <algorithm>
#include "view.hpp"
#include "controls.cc"

extern "C" bool cpp_checked_byte_lanes(const uint8_t *a, size_t na, const uint8_t *b, size_t nb,
                                       uint8_t *d, size_t nd, uint64_t x, uint64_t y,
                                       uint64_t pos, uint64_t stop, uint64_t reject) {
    if (!opt::valid(a, na) || !opt::valid(b, nb) || !opt::valid(d, nd) ||
        !opt::disjoint(a, na, d, nd) || !opt::disjoint(b, nb, d, nd)) return false;
    if (stop <= pos) return true;
    const auto available = [](size_t n, uint64_t i) -> uint64_t { return i < n ? n-i : 0; };
    const size_t count = std::min({stop-pos, available(na,x), available(nb,y), available(nd,pos)});
    return (!count || cpp_sum(a+x, b+y, d+pos, count, reject)) && count == stop-pos;
}
