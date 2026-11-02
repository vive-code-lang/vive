#include "bench.hpp"
#include <array>
using Word = std::uint64_t;
using Kernel = bool (*)(Word, Word *);

static Word nearest_even(Word x) {
    if (!x) return 0;
    unsigned exponent = 0;
    for (Word rest = x; rest >>= 1;) ++exponent;
    Word sig;
    if (exponent <= 52) sig = x << (52 - exponent);
    else {
        const auto shift = exponent - 52;
        const Word step = Word{1} << shift, remainder = x % step;
        sig = x >> shift;
        if (remainder > step / 2 || (remainder == step / 2 && (sig & 1))) ++sig;
    }
    return (Word(exponent + 1022) << 52) + sig;
}
bench::Sample bench::exercise(void *symbol, const Settings &s) {
    const auto kernel = reinterpret_cast<Kernel>(symbol);
    std::array<Word,256> values{};
    for (unsigned i = 0; i < values.size(); ++i) {
        const Word r = UINT64_C(0x9e3779b97f4a7c15) * (i + 1);
        const unsigned shift = 1 + i % 11;
        const Word sig = (Word{1} << 52) | (r & ((Word{1} << 52)-1));
        std::array<Word,3> cases{i ? r & 1023 : 0, r, (sig << shift) + (Word{1} << (shift-1)) + i % 3 - 1};
        unsigned mode = s.shape == "small" ? 0 : s.shape == "wide" ? 1 : s.shape == "ties" ? 2 : i % 3;
        values[i] = cases[mode];
        for (Word value : cases) {
            Word out = ~nearest_even(value);
            require(kernel(value, &out) && out == nearest_even(value), "incorrect binary64 rounding");
        }
    }
    Word result = 0;
    return measure(s, [&](Word i) {
        const auto ok = kernel(values[(i + s.seed) % values.size()], &result);
        return (result ^ i) + ok;
    });
}
