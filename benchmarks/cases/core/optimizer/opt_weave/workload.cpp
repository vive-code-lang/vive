#include "opt_driver.hpp"
#include <algorithm>

namespace bench {
using opt::Word;
using Weave = bool (*)(Word, Word, Word, Word, Word, Word *);

static Word oracle(Word n, Word first, Word left, Word right) {
    const Word middle = first < n ? first + std::min(left, n - first) : first;
    const Word end = middle < n ? middle + std::min(right, n - middle) : middle;
    std::vector<Word> result(n);
    Word a = first, b = middle, out = first;
    while (a < middle && b < end) { result[out++] = 17 + a++; result[out++] = 17 + b++; }
    while (a < middle) result[out++] = 17 + a++;
    while (b < end) result[out++] = 17 + b++;
    Word hash = 33 + middle;
    for (Word value : result) hash = hash * 33 + value;
    return hash;
}

Sample exercise(void *symbol, const Settings &s) {
    auto fn = reinterpret_cast<Weave>(symbol);
    const Word right = s.shape == "balanced" ? 115 : 19;
    std::array<Word, 16> first{};
    for (std::size_t i = 0; i < first.size(); ++i) {
        first[i] = (s.seed + i) % 23;
        Word out = 0;
        require(fn(256, first[i], 115, right, 256, &out) &&
                out == oracle(256, first[i], 115, right), "wrong interleaved runs");
    }
    Word empty = 0;
    require(fn(0, 0, 0, 0, 0, &empty) && empty == 33, "empty weave");
    return measure(s, [&](Word i) { Word out; require(fn(256, first[i%16], 115, right, 256, &out), "weave refused"); return out; });
}
} // namespace bench
