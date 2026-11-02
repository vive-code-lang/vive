#include "bench.hpp"
#include <array>
#include <vector>

namespace {
using Byte = std::uint8_t;
using Word = std::uint64_t;
using Append = bool (*)(const Byte *, std::size_t, Byte *, std::size_t,
                        Word, Word, Word, Word, Word, Word, Word *);
constexpr std::size_t n = 65536;
struct Span { std::size_t capacity, prefix, first, stop; };
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    const auto append = reinterpret_cast<Append>(symbol);
    std::array<Byte,n> input;
    for (std::size_t i = 0; i < n; ++i) input[i] = 'A' + i % 23;
    std::vector<Span> spans;
    if (settings.shape == "all-offsets") {
        for (std::size_t prefix = 0; prefix < 8; ++prefix)
            for (std::size_t first = 0; first < 8; ++first)
                spans.push_back({prefix+n-8, prefix, first, first+n-8});
    } else {
        const bool shifted = settings.shape.substr(0,7) == "shifted";
        const bool grow = settings.shape.find("grow") != settings.shape.npos;
        const std::size_t prefix = shifted ? 3 : 0, first = shifted ? 1 : 0;
        spans.push_back({grow ? prefix : prefix+n, prefix, first, n-first});
    }
    std::vector<Byte> output(n+16,0xa5);
    Word result = 0;
    auto call = [&](const Span &s) {
        return append(input.data(),n,output.data(),output.size(),s.capacity,s.prefix,
                      s.first,s.stop,0,0,&result);
    };
    for (const auto &s : spans) {
        std::fill(output.begin(),output.end(),0xa5);
        auto expected = output;
        std::fill_n(expected.begin(),s.prefix,'A');
        std::copy(input.begin()+s.first,input.begin()+s.stop,expected.begin()+s.prefix);
        const auto size = s.prefix+s.stop-s.first;
        const auto capacity = std::max(size,s.capacity);
        require(call(s) && result == 33*size+capacity && output == expected,
                "incorrect typed-slice append bytes, capacity or untouched suffix");
    }
    const auto start = settings.seed % spans.size();
    return measure(settings, [&](Word i) {
        const bool ok = call(spans[(start+i)%spans.size()]);
        return result + output[i%8] + ok;
    });
}
