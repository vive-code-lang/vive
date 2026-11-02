#include "text_corpus.hpp"
using namespace primitive;

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using Ranges = bool (*)(const Byte *, std::size_t, Word, Word *);
    auto ranges = reinterpret_cast<Ranges>(symbol);
    auto text = text_corpus(settings.shape, settings.seed);
    constexpr Word rounds = 128;
    Word expected = 17;
    for (Word i = 0; i < rounds; ++i) {
        const Word lo = i & 63, mid = (7*i+3) & 63;
        expected *= 33;
        if (text.boundary(lo)) {
            expected = (expected + 1)*33;
            if (text.boundary(lo+mid))
                expected = ((expected+1)*33 + text_size-lo-mid)*33 + mid;
        }
    }
    Word result = 0;
    require(ranges(text.data(), text_size, rounds, &result) && result == expected,
            "UTF-8 range/split digest");
    Byte invalid = 0xff;
    require(!ranges(&invalid, 1, rounds, &result), "invalid range input accepted");
    return measure(settings, [&](Word) {
        ranges(text.data(), text_size, rounds, &result);
        return result;
    });
}
