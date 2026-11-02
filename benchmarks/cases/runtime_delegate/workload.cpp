#include "bench.hpp"

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using Word = std::uint64_t;
    const auto delegate = reinterpret_cast<bool (*)(Word, Word *)>(symbol);
    auto handoff = [&](Word word) {
        Word received = ~word;
        require(delegate(word, &received) && received == word, "delegated channel lost the input word");
        return received;
    };
    handoff(0);
    handoff(settings.seed);
    handoff(UINT64_MAX);
    return measure(settings, [&](Word i) { return handoff(settings.seed + i); });
}
