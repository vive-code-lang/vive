#pragma once
#include <algorithm>
#include <cstdint>
#include <random>

namespace bench {
// Fisher-Yates with an explicit bounded draw gives the same corpus order in libc++ and libstdc++.
template<class Range>
void shuffle_corpus(Range &items, std::uint64_t seed) {
    std::mt19937_64 random(seed);
    for (std::uint64_t count = items.size(); count > 1; --count) {
        const auto threshold = (std::uint64_t{0} - count) % count;
        auto value = random();
        while (value < threshold)
            value = random();
        std::swap(items[count - 1], items[value % count]);
    }
}
} // namespace bench
