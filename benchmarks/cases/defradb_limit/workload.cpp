// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "policy_history.hpp"

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using policy::Frame;
    using policy::Word;
    const auto entry = reinterpret_cast<policy::Entry>(symbol);
    policy::check_refusals<5>(entry);
    // Unbounded counts, modulo row arithmetic, noncanonical true and trailing words.
    policy::check(entry, Frame<5>{0, 0, 0, 3, UINT64_MAX}, 2);
    policy::check(entry, Frame<5>{0, UINT64_MAX, 0, UINT64_MAX, 0}, 1);
    policy::check(entry, Frame<5>{UINT64_MAX, UINT64_MAX, 0, 0, UINT64_MAX}, 0);
    policy::check(entry, Frame<6>{1, 2, 1, 0, 0, 17}, 1);

    const bool offset_page = settings.shape == "offset-page";
    require(offset_page || settings.shape == "single-row", "unknown limit history");
    const Word offset = offset_page ? 2048 : 0;
    const Word page = offset_page ? 64 : 1;
    std::vector<Frame<5>> frames;
    for (Word row = 0; row <= offset + page; ++row) {
        const Word returned = row < offset ? 0 : row - offset;
        frames.push_back({1, page, offset, row, returned});
    }
    // Expected actions follow the node's verified skipped and returned row ranges.
    return policy::replay(entry, settings, frames, [&](std::size_t step) -> Word {
        if (step < offset) return 1;
        if (step < offset + page) return 2;
        return 0;
    });
}
