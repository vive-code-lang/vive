// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <array>
#include <cfenv>
#include <cmath>
#include <cstring>

namespace {
using Word = std::uint64_t;
using Entry = bool (*)(Word, Word, Word, Word, Word *);
Word bits(double value) {
    Word out;
    std::memcpy(&out, &value, sizeof(out));
    return out;
}
struct Inputs { double left, right; bool accepts; };
constexpr Inputs corpus[] = {{127,21,true},{-123.75,3.5,true},{0x1p58,-3,true},{1e40,1,false}};
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    const auto entry = reinterpret_cast<Entry>(symbol);
    for (const auto input : corpus) for (Word operation = 0; operation != 2; ++operation) {
        Word out = 19;
        std::feclearexcept(FE_ALL_EXCEPT);
        const bool ok = entry(bits(input.left), bits(input.right), 64, operation, &out);
        const bool inexact = std::fetestexcept(FE_INEXACT);
        bench::require(ok == input.accepts, "AVExpr admission differs");
        if (!ok) { bench::require(out == 19 && !inexact, "refused operands changed the result or flags"); continue; }
        const Word left = static_cast<std::int64_t>(input.left), right = static_cast<std::int64_t>(input.right);
        bench::require(out == (operation ? left | right : left & right), "AVExpr result differs");
        bench::require(inexact == (input.left == -123.75), "AVExpr floating environment differs");
    }
    Word out = 7;
    bench::require(entry(bits(-2147483648.75), bits(3), 32, 1, &out) &&
                   !entry(bits(2147483648.0), bits(3), 32, 1, &out) &&
                   !entry(UINT64_C(0x7ff8000000000001), bits(3), 64, 0, &out) &&
                   !entry(bits(1), bits(2), 0, 0, &out), "AVExpr domain edge differs");
    const auto index = settings.shape == "integers" ? 0 : settings.shape == "fractional" ? 1 :
                       settings.shape == "wide" ? 2 : 3;
    const Word left = bits(corpus[index].left), right = bits(corpus[index].right);
    return bench::measure(settings, [&](Word i) {
        Word value = 19;
        const bool ok = entry(left, right, 64, i & 1, &value);
        return value + ok;
    });
}
