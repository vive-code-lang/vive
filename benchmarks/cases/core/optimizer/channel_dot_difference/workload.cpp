// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include "rows.hpp"
#include <algorithm>
#include <bit>
#include <random>

namespace bench {
using Dot = bool (*)(const uint8_t *, size_t, uint8_t *, size_t, uint64_t);

static void put(std::span<uint8_t> dst, size_t i, double value) {
    auto bits = std::bit_cast<uint64_t>(value);
    for (int j = 0; j < 8; ++j) dst[8*i+j] = bits >> (8*j);
}

Sample exercise(void *symbol, const Settings &s) {
    auto dot = reinterpret_cast<Dot>(symbol);
    size_t n = std::stoul(std::string(s.shape));
    std::vector<uint8_t> storage, expected(n*8, 173);
    auto [src,dst] = rows(storage, s.seed, std::array{n*64+3, n*8+1});
    src = src.subspan(3);
    dst = dst.subspan(1);
    std::mt19937 rng(s.seed);
    for (size_t i = 0; i < n; ++i) {
        int x[8];
        for (size_t j = 0; j < 8; ++j) {
            x[j] = 2*int(rng()%1024) - 1023;
            put(src, 8*i+j, x[j]);
        }
        put(expected, i, x[0]*x[1] + x[2]*x[3] - x[4]*x[5] - x[6]*x[7]);
    }
    // The rounded product is exactly one. A fused multiply-add would keep the residual.
    double first[] = {1+0x1p-27, 1-0x1p-27, -1, 1, 0, 0, 0, 0};
    for (size_t j = 0; j < 8; ++j) put(src, j, first[j]);
    put(expected, 0, 0);
    auto run = [&](size_t bytes) { return dot(src.data(),bytes,dst.data(),dst.size(),n); };
    auto partial = expected;
    std::fill(partial.end()-8,partial.end(),173);
    require(!run(src.size()-1) && std::ranges::equal(dst,partial), "short final record");
    require(run(src.size()) && std::ranges::equal(dst,expected), "complete record map");
    return measure(s, [&](uint64_t) {
        require(run(src.size()), "timed record map");
        return dst.back();
    });
}
}
