#include "bench.hpp"
#include <vector>

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using Word = std::uint64_t;
    const auto entry = reinterpret_cast<bool (*)(const Word *, std::size_t, Word *)>(symbol);
    std::vector<Word> words(settings.shape == "grow" ? 1 : 512);
    for (std::size_t i = 0; i < words.size(); ++i) words[i] = settings.seed + i;
    const auto original = words;
    Word result = ~settings.seed;
    require(!entry(nullptr, 0, &result) && result == ~settings.seed, "empty entry published an output");
    require(entry(words.data(), words.size(), &result) && result == settings.seed + 1 && original == words,
            "copied entry modified caller storage or returned the wrong word");
    return measure(settings, [&](Word i) {
        words.front() = settings.seed + i;
        require(entry(words.data(), words.size(), &result), "copied entry refused");
        return result;
    });
}
