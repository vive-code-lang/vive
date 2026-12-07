// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "view.hpp"
#include <bit>
#include <cstring>

struct Plane { uint64_t first, stride; };

static void sum_row(const uint8_t *x, const uint8_t *y, uint8_t *to, uint64_t n) {
    for (size_t t = 0; t < n; ++t) {
        uint16_t cell = x[t] + y[t];
        if constexpr (std::endian::native == std::endian::big) cell = (cell << 8) | (cell >> 8);
        std::memcpy(to + 2*t, &cell, sizeof cell);
    }
}

extern "C" bool cpp_strided_sum(const Plane *left, const Plane *right, Plane *out,
    const uint8_t *a, size_t na, const uint8_t *b, size_t nb, uint8_t *dst, size_t nd,
    uint64_t rows, uint64_t width) {
    constexpr auto size = sizeof(Plane);
    const auto readable = [&](const void *p, size_t n) {
        return opt::valid(p,n) && opt::disjoint(p,n,out,size) && opt::disjoint(p,n,dst,nd);
    };
    const auto aligned = [](const Plane *p) { return uintptr_t(p) % alignof(Plane) == 0; };
    if (!aligned(left) || !aligned(right) || !aligned(out) ||
        !opt::valid(out,size) || !opt::valid(dst,nd) || !opt::disjoint(out,size,dst,nd) ||
        !readable(left,size) || !readable(right,size) || !readable(a,na) || !readable(b,nb))
        return false;
    auto i = left->first, j = right->first;
    while (rows) {
        auto k = out->first;
        if (i > na || width > na - i || j > nb || width > nb - j ||
            k > nd || width > (nd - k) / 2) return false;
        if (width) sum_row(a+i,b+j,dst+k,width);
        if (out->stride > UINT64_MAX - k) return false;
        out->first = k + out->stride;
        if (--rows == 0) break;
        if (left->stride > UINT64_MAX - i || right->stride > UINT64_MAX - j) return false;
        i += left->stride;
        j += right->stride;
    }
    return true;
}
