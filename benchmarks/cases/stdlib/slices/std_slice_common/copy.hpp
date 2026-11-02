#pragma once
#include "bench.hpp"
#include <vector>

namespace slice_bench {
using Word = std::uint64_t;
using Copy = bool (*)(const std::uint8_t *, std::size_t, std::uint8_t *, std::size_t,
                     Word, Word, Word, Word, Word, Word, Word, Word *);

inline bench::Sample copy(void *symbol, const bench::Settings& settings, bool single) {
    auto entry = reinterpret_cast<Copy>(symbol);
    const Word n = 512, first = settings.shape == "whole" ? 0 : 127;
    const Word count = settings.shape == "whole" ? n : 256, m = count+2;
    std::vector<Word> raw(n+m), output(n+m);
    for (Word i = 0; i < raw.size(); ++i) {
        Word bits = UINT64_C(0x9e3779b97f4a7c15)*(i+17) ^ UINT64_C(0x7ff80000651209af);
        raw[i] = single ? static_cast<std::uint32_t>(bits) : bits;
    }
    auto expected = raw;
    std::copy_n(raw.begin()+n+1, count, expected.begin()+first);
    auto run = [&] {
        Word status = 0;
        auto in = reinterpret_cast<const std::uint8_t *>(raw.data());
        auto out = reinterpret_cast<std::uint8_t *>(output.data());
        bench::require(entry(in, raw.size()*8, out, output.size()*8, n, n, m, 1,
                             count, first, first+count, &status) && status == n*4+1,
                       "typed slice copy failed");
        Word digest = 17;
        for (auto bits : output) digest = digest*131 + bits;
        return digest;
    };
    run();
    bench::require(output == expected, "typed copy changed source, destination guards, or payload bits");
    if (!settings.calls) return {0,0};
    for (Word i=0; i<std::min<Word>(settings.calls, 64); ++i) run();
    auto clock = [&](Word reset) {
        Word ticks = 0;
        bench::require(entry(nullptr,0,nullptr,0,UINT64_MAX,reset,0,0,0,0,0,&ticks), "copy clock failed");
        return ticks;
    };
    clock(1);
    Word checksum = 0;
    for (Word i=0; i<settings.calls; ++i) checksum += run();
    return {clock(0), checksum};
}
} // namespace slice_bench
