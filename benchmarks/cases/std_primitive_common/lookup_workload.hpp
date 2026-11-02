#pragma once
#include "packed_corpus.hpp"

namespace packed {
inline bench::Sample exercise_lookup(void *symbol, const bench::Settings &settings, bool map) {
    using Lookup = bool (*)(const std::uint8_t *, std::size_t, const std::uint8_t *,
                            std::size_t, Word, Word *);
    auto lookup = reinterpret_cast<Lookup>(symbol);
    constexpr unsigned count = 128;
    const bool mixed = settings.shape == "shared-prefix-misses";
    Key keys, queries;
    Word expected = 1;
    for (unsigned i = 0; i < count; ++i) {
        append_key(keys, lookup_key(i, mixed));
        unsigned rank = permutation(i, count, settings.seed);
        auto query = lookup_key(rank, mixed);
        if (mixed && i%4 == 0) {
            query.front() = 'x';
            expected = fold(expected, 31);
        } else {
            expected = fold(fold(fold(expected, query.size()), query.front()), query.back());
            if (map) expected = fold(fold(expected, rank), rank ^ 90);
        }
        append_key(queries, query);
    }
    Word answer = 0;
    auto call = [&] { return lookup(keys.data(), keys.size(), queries.data(), queries.size(), count, &answer); };
    bench::require(call() && answer == expected, "packed lookup build/probe/drop digest");
    return bench::measure(settings, [&](Word) { call(); return answer; });
}
}
