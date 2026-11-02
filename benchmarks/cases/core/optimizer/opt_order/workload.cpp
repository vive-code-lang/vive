// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "opt_driver.hpp"
#include <cstring>

namespace bench {
using opt::Word;
using Order = bool (*)(const std::uint8_t *, std::size_t, const std::uint8_t *, std::size_t, Word *);

Sample exercise(void *symbol, const Settings &settings) {
    auto compare = reinterpret_cast<Order>(symbol);
    constexpr std::size_t key = 40, rows = 32;
    constexpr const char *keys[] = {
        "bae-59cc17c9-61e8-5312-9a55-bd44b8944076", "bae-e9c848ff-9975-5349-bfdb-46fc9910ae9a",
        "bae-8b8664b6-e141-5e67-a876-d2659b70ca01", "bae-3a0d333a-237d-5693-8262-2ce8569605fb",
    };
    auto left = opt::bytes(key * rows, settings.seed), right = left;
    bool prefix = settings.shape == "prefix";
    if (!prefix) {
        for (std::size_t i = 0; i < rows; ++i) {
            std::memcpy(left.data() + i * key, keys[i % 4], key);
            std::memcpy(right.data() + i * key, keys[(i + 1) % 4], key);
        }
    }
    auto run = [&](Word i) {
        auto start = i % rows * key;
        auto n = key - (prefix && (i & 1)), m = key - (prefix && !(i & 1));
        Word result;
        require(compare(left.data() + start, n, right.data() + start, m, &result), "key refused");
        return result;
    };
    for (Word i = 0; i < rows; ++i) {
        Word expected = prefix ? ((i & 1) ? 0 : 2) :
            (std::strcmp(keys[i % 4], keys[(i + 1) % 4]) < 0 ? 0 : 2);
        require(run(i) == expected, "wrong unsigned byte order");
    }
    Word equal;
    require(compare(left.data(), key, left.data(), key, &equal) && equal == 1, "aliased equal views differ");
    require(compare(nullptr, 0, left.data(), 1, &equal) && equal == 0, "empty prefix order");
    return measure(settings, run);
}
}
