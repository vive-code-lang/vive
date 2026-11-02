// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "policy_history.hpp"

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using policy::Frame;
    using policy::Word;
    const auto entry = reinterpret_cast<policy::Entry>(symbol);
    policy::check_refusals<4>(entry);
    // Drained and invalid populated states, full-width words and an ignored suffix.
    policy::check(entry, Frame<4>{1, 1, 1, 8}, 3);
    policy::check(entry, Frame<4>{1, 2, 0, 8}, std::nullopt);
    policy::check(entry, Frame<4>{UINT64_MAX, UINT64_MAX, 1, 0}, std::nullopt);
    policy::check(entry, Frame<4>{0, UINT64_MAX, UINT64_MAX, UINT64_MAX}, 0);
    policy::check(entry, Frame<5>{UINT64_MAX, 0, 0, UINT64_MAX, 29}, 2);

    const bool indexed = settings.shape == "single-indexed";
    require(indexed || settings.shape == "scanned-page", "unknown backward cursor history");
    const Word page = indexed ? 1 : 64;
    std::vector<Frame<4>> frames{{0, 0, Word(indexed), 0}};
    for (Word count = page; count > 0; --count)
        frames.push_back({1, 0, Word(indexed), count});
    frames.push_back({1, 0, Word(indexed), 0});
    // Each registered node fills once, returns the observed rows and then drains.
    return policy::replay(entry, settings, frames, [&](std::size_t step) -> Word {
        if (step == 0) return indexed ? 0 : 1;
        if (step <= page) return 2;
        return 3;
    });
}
