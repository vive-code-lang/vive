// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "opt_driver.hpp"

namespace bench {
using opt::Word;

Sample exercise(void *symbol, const Settings &s) {
    auto fn = reinterpret_cast<bool (*)(Word, Word *, Word *)>(symbol);
    auto check = [&](Word tag) {
        const Word code = tag % 4;
        const Word n = tag / 16 == 8 && code ? 1 + (tag / 4) % 4 : 0;
        const Word bytes = n ? n << (code - 1) : 0;
        Word pair[2] = {99, 99};
        require(fn(tag, pair + 1, pair) && pair[1] == n && pair[0] == bytes, "wrong pixel layout");
    };
    for (Word tag = 0; tag < 256; ++tag) check(tag);
    check(UINT64_MAX);
    check((UINT64_C(1) << 32) + 0x89);
    Word saved = 99;
    require(!fn(0x89, &saved, &saved) && saved == 99, "overlapping results");
    require(!fn(0x89, &saved, nullptr) && saved == 99, "missing stride");
    require(!fn(0x89, nullptr, &saved) && saved == 99, "missing channels");

    std::array<std::uint8_t, 8192> tags;
    Word seed = s.seed | 1;
    for (auto &tag : tags) {
        const Word x = opt::next(seed);
        tag = s.shape == "hot" && x % 10 ? 0x89 : 0x80 + x % 17;
    }
    return measure(s, [&](Word i) {
        Word pair[2];
        require(fn(tags[i % tags.size()], pair, pair + 1), "pixel lookup refused");
        return pair[0] * 256 + pair[1];
    });
}
}
