// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <array>
using Word = std::uint64_t;
static Word expected(Word n, Word mode) {
    Word h = 7;
    auto visit = [&](Word index) {
        const Word rank = mode == 0 ? index : 2 * index;
        const Word tag = 3 * rank + (mode == 0 ? 1 + index % 2 : 1);
        h = (33 * h + rank) * 33 + tag;
    };
    if (mode == 0) {
        if (n) visit(0);
        h = 33 * h + 61;
        for (Word i = 0; i < 2 * n; ++i) visit(i);
        h = 33 * h + 62;
        for (Word i = 1; i < 2 * n; ++i) visit(i);
        if (n) visit(0);
    } else {
        for (Word i = 0; i < n; ++i) {
            visit(i);
            for (Word j = i + 1; j < std::min(n, i + 9); ++j) visit(j);
            visit(i);
        }
    }
    return h;
}
bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    auto run = reinterpret_cast<bool (*)(Word, Word, Word *)>(symbol);
    Word mode = settings.shape == "interleaved" ? 0 : 1;
    require(mode == 0 || settings.shape == "equal-window8", "unknown clone traversal");
    Word h = 0;
    for (Word n : {0, 1, 32, 128}) require(run(n, mode, &h) && h == expected(n, mode), "forked union digest");
    h = UINT64_MAX;
    require(!run(16, 2, &h) && h == UINT64_MAX, "clone admission");
    return measure(settings, [&](Word i) { return run(i % 2 ? 32 : 128, mode, &h) ? h : 0; });
}
