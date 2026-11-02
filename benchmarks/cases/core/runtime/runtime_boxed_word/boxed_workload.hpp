#pragma once
#include "bench.hpp"

inline bench::Sample boxed_roundtrip(void *symbol, const bench::Settings &settings) {
    using Word = std::uint64_t;
    const auto box = reinterpret_cast<bool (*)(Word, Word, Word, Word, Word *)>(symbol);
    const Word spare = settings.shape == "trim" ? 1 : 0;
    for (Word count : {Word{0}, Word{1}, Word{256}}) {
        Word result = 0, expected = 7;
        for (Word i = count; i; --i) expected = expected * 33 + settings.seed + i - 1;
        bench::require(box(count, spare, settings.seed, 0, &result) && result == expected,
                       "boxed slice changed an element while restoring the vector");
    }
    return bench::measure(settings, [&](Word i) {
        Word result = 0;
        bench::require(box(256, spare, settings.seed + i, 0, &result), "boxed conversion refused");
        return result;
    });
}
