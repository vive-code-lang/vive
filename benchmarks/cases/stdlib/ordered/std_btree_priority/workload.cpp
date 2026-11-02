#include "bench.hpp"
#include <array>
#include <random>

using Word = std::uint64_t;
using Compare = bool (*)(Word, Word, Word, Word, Word *);
using Pair = std::array<Word, 4>;

static Word oracle(const Pair &p) {
    Word first = p[0], second = p[1];
    if (first == second) { first = p[2]; second = p[3]; }
    Word order = 1 + (first > second) - (first < second);
    return (33 * order + p[2]) * 33 + p[3] + 1;
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    auto compare = reinterpret_cast<Compare>(symbol);
    require(settings.shape == "mixed-tier-tie-and-equal", "unknown priority comparison shape");
    auto verify = [&](const Pair &p) {
        Word result = UINT64_MAX;
        require(compare(p[0], p[1], p[2], p[3], &result) && result == oracle(p), "projected order or payload changed");
    };
    for (Word x = 0; x < 5; ++x) for (Word y = 0; y < 5; ++y)
        for (Word z = 0; z < 5; ++z) for (Word w = 0; w < 5; ++w) verify({x, y, z, w});
    std::array<Pair, 128> pairs;
    std::mt19937_64 random(settings.seed);
    for (std::size_t i = 0; i < pairs.size(); ++i) {
        auto &p = pairs[i];
        p = {random(), random(), random(), random()};
        if (i % 3 != 0) p[1] = p[0];
        if (i % 3 == 2) p[3] = p[2];
        verify(p);
    }
    return measure(settings, [&](Word i) {
        const auto &p = pairs[i % pairs.size()];
        Word result;
        compare(p[0], p[1], p[2], p[3], &result);
        return result;
    });
}
