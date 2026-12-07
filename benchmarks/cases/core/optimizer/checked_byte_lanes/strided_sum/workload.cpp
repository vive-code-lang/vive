// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include "rows.hpp"

struct Plane { uint64_t first, stride; };

namespace bench {
using Word = uint64_t;
using Add = bool (*)(const Plane *, const Plane *, Plane *, const uint8_t *, size_t,
                     const uint8_t *, size_t, uint8_t *, size_t, Word, Word);

Sample exercise(void *symbol, const Settings &s) {
    auto add = reinterpret_cast<Add>(symbol);
    constexpr size_t height = 13;
    size_t width = std::stoul(std::string(s.shape));
    Plane left{1, width + 3}, right{3, width + 5}, out{1, 2 * width + 7};
    std::vector<uint8_t> storage;
    auto [a,b,dst] = rows(storage, s.seed, std::array<size_t,3>{
        height * left.stride, height * right.stride, height * out.stride});
    std::vector<uint8_t> expected(dst.begin(), dst.end());
    require(!add(&left, &right, &left, a.data(), a.size(), b.data(), b.size(),
                 dst.data(), dst.size(), height, width) && left.first == 1 &&
            std::ranges::equal(dst, expected), "overlapping cursors");
    for (size_t r = 0; r < height; ++r) {
        for (size_t i = 0; i < width; ++i) {
            uint8_t x = s.seed + i * 19 + r, y = (s.seed >> 8) + i + r * 37;
            a[left.first + r * left.stride + i] = x;
            b[right.first + r * right.stride + i] = y;
            size_t pos = out.first + r * out.stride + 2 * i;
            expected[pos] = x + y;
            expected[pos + 1] = (x + y) >> 8;
        }
    }
    auto invoke = [&](size_t n) {
        out.first = 1;
        return add(&left, &right, &out, a.data(), a.size(), b.data(), b.size(),
                   dst.data(), n, height, width);
    };
    const auto last = 1 + (height - 1) * out.stride;
    auto partial = expected;
    std::copy(dst.begin() + last, dst.end(), partial.begin() + last);
    require(!invoke(last + 2 * width - 1) && out.first == last &&
            std::ranges::equal(dst, partial), "short final row");
    require(invoke(dst.size()) && out.first == last + out.stride &&
            std::ranges::equal(dst, expected), "complete rows");
    return measure(s, [&](Word i) {
        require(invoke(dst.size()), "timed row addition");
        return out.first + dst[i % dst.size()];
    });
}
}
