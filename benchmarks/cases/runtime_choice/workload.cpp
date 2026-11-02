#include "bench.hpp"
#include <vector>

namespace {
using Word = std::uint64_t;
using Table = bool (*)(Word, Word, Word, Word *);

Word expected(Word n, Word seed, Word mode) {
    std::vector<Word> scores;
    for (Word i = 0; i < n; ++i) {
        seed = seed * 6364136223846793005ULL + 1442695040888963407ULL;
        const bool pair = mode == 1 ? (i & 1) : mode == 2 && (seed >> 63);
        scores.push_back(seed + (pair ? 3 * (seed ^ i) : 0));
    }
    Word digest = 14695981039346656037ULL;
    for (auto it = scores.rbegin(); it != scores.rend(); ++it)
        digest = (digest ^ *it) * 1099511628211ULL;
    return digest;
}
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    const auto table = reinterpret_cast<Table>(symbol);
    const Word n = settings.shape == "short" ? 32 : 512;
    const Word mode = settings.shape == "short" ? 0 : settings.shape == "alternating" ? 1 : 2;
    for (Word length : {Word{0}, Word{1}, n}) {
        Word result = 0;
        require(table(length, settings.seed, mode, &result) && result == expected(length, settings.seed, mode),
                "tagged table produced the wrong reverse digest");
    }
    return measure(settings, [&](Word i) {
        Word digest = 0;
        require(table(n, settings.seed + i, mode, &digest), "tagged table refused");
        return digest;
    });
}
