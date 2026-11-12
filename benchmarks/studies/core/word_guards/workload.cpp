#include "bench.hpp"
#include <limits>

namespace bench {
Sample exercise(void *symbol, const Settings &s) {
    using Word = std::uint64_t;
    if (s.shape == "keep") {
        auto keep = reinterpret_cast<bool (*)(Word, Word *)>(symbol);
        for (Word x = 0; x <= 18; ++x) {
            Word out = 93;
            const bool fits = 2 <= x && x <= 17;
            require(keep(x, &out) == fits && out == (fits ? x : 93), "constant shift admission");
        }
        return measure(s, [&](Word i) {
            Word out = 0;
            return keep((s.seed + i) % 20, &out) ? out : 0;
        });
    }
    auto shift = reinterpret_cast<bool (*)(Word, Word, Word *)>(symbol);
    constexpr Word max = std::numeric_limits<Word>::max();
    for (Word x : {Word{0}, Word{1}, Word{2}, max / 2, max}) {
        for (Word n : {Word{0}, Word{1}, Word{63}, Word{64}, max}) {
            const bool fits = n < 64 && x <= (max >> n);
            Word out = 93;
            require(shift(x, n, &out) == fits && out == (fits ? x << n : 93),
                    "exact shift: outcome, result or refusal write");
        }
    }
    return measure(s, [&](Word i) {
        Word out = 0;
        return shift(i ^ s.seed, i % 65, &out) ? out : 0;
    });
}
}
