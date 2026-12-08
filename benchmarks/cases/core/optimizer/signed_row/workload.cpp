// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include "rows.hpp"
#include <algorithm>
#include <array>

namespace bench {
using Row = bool (*)(const uint8_t *,size_t,uint8_t *,size_t,uint64_t);
using Bytes = std::vector<uint8_t>;

static void put(std::span<uint8_t> a, size_t i, uint32_t bits) {
    for (unsigned k = 0; k < 4; ++k) a[4*i+k] = bits >> (8*k);
}

Sample exercise(void *symbol, const Settings &s) {
    auto row = reinterpret_cast<Row>(symbol);
    const std::array<int32_t,7> input{0, 1, -1, 16777219, -16777217, INT32_MIN, INT32_MAX};
    const std::array<uint32_t,7> bits{0, 0x3f800000, 0xbf800000, 0x4b800002, 0xcb800000, 0xcf000000, 0x4f000000};
    const std::string shape(s.shape);
    size_t end;
    const size_t n = std::stoul(shape, &end);
    const bool paired = end < shape.size();
    const size_t offset = paired ? std::stoul(shape.substr(end)) : 0;
    Bytes storage;
    auto [src,out] = rows(storage,s.seed,std::array{4*n,4*n+offset}, paired ? 64 : 16);
    auto dst = out.subspan(offset);
    Bytes expected(dst.begin(),dst.end());
    for (size_t i = 0; i < n; ++i) {
        auto j = (s.seed % input.size() + i) % input.size();
        put(src,i,input[j]);
        put(expected,i,bits[j]);
    }
    auto run = [&](size_t size) { return row(src.data(),size,dst.data(),dst.size(),n); };
    auto partial = expected;
    std::fill(partial.end()-4,partial.end(),173);
    require(!run(src.size()-1) && std::ranges::equal(dst,partial), "partial signed row");
    require(run(src.size()) && std::ranges::equal(dst,expected), "complete signed row");
    return measure(s, [&](uint64_t) {
        require(run(src.size()), "timed signed row");
        return dst[3] + dst.back();
    });
}
}
