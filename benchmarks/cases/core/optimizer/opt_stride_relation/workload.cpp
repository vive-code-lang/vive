// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <array>
#include <cstdint>
#include <string_view>

namespace bench {
using Word = std::uint64_t;
using Relation = bool (*)(Word, Word, Word, Word, Word, Word, Word, Word, Word *);

struct Grid {
    Word start, width, rows, pitch;
};
struct Shape {
    std::string_view name;
    Grid left, right;
};

// The first ten are the original fixed grid client. The other shapes exercise
// the 257:1 plane geometry and refusal boundaries at the same public entry.
constexpr Shape shapes[] = {
    {"equal-4096", {0,2,4096,8}, {4,2,4096,8}},
    {"equal-128", {0,2,128,8}, {4,2,128,8}},
    {"equal-9", {0,2,9,8}, {4,2,9,8}},
    {"right-singleton", {0,2,4096,8}, {8*4094+4,2,1,0}},
    {"left-singleton", {8*4094+4,2,1,0}, {0,2,4096,8}},
    {"ratio-3", {0,2,4096,8}, {4,2,1300,24}},
    {"unequal-17", {0,2,4096,8}, {3,2,4096,17}},
    {"separate", {0,2,4096,8}, {8*4096+4,2,4096,8}},
    {"overlap", {0,2,4096,8}, {1,2,4096,8}},
    {"ratio-97", {0,2,4096,8}, {4,2,43,8*97}},
    {"ratio-257-128", {0,2,128,8}, {4,2,128,8*257}},
    {"ratio-257-512", {0,2,512,8}, {4,2,512,8*257}},
    {"ratio-257-4096", {0,2,4096,8}, {4,2,4096,8*257}},
};

Word expected(Grid a, Grid b) {
    if (a.start + (a.rows-1)*a.pitch + a.width <= b.start ||
        b.start + (b.rows-1)*b.pitch + b.width <= a.start) return 0;
    Word i = 0, j = 0;
    while (i < a.rows && j < b.rows) {
        Word left = a.start + i*a.pitch, right = b.start + j*b.pitch;
        if (left < right + b.width && right < left + a.width) return 2;
        if (left <= right) ++i; else ++j;
    }
    return 1;
}

Sample exercise(void *symbol, const Settings &settings) {
    auto classify = reinterpret_cast<Relation>(symbol);
    const Shape *shape = nullptr;
    for (const auto &candidate : shapes) if (candidate.name == settings.shape) shape = &candidate;
    require(shape != nullptr, "unknown grid shape");
    auto a = shape->left, b = shape->right;
    const Word kind = expected(a,b);
    auto call = [&](Word i) {
        Word output = 99, offset = (settings.seed + i) & 3;
        require(classify(a.start+offset,a.width,a.rows,a.pitch,
                         b.start+offset,b.width,b.rows,b.pitch,&output), "valid grid refused");
        return output;
    };
    for (Word i = 0; i < 16; ++i) require(call(i) == kind, "wrong grid relation");
    Word out = 99;
    require(!classify(UINT64_MAX-1,4,1,0,0,1,1,0,&out) && out == 99, "overflow published");
    require(!classify(0,3,2,2,4,2,1,0,&out) && out == 99, "invalid pitch published");
    require(classify(0,0,UINT64_MAX,UINT64_MAX,0,2,1,0,&out) && out == 0, "empty grid refused");
    return measure(settings,call);
}
}
