// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <array>
#include <optional>
#include <vector>
using Word = std::uint64_t;
using Byte = std::uint8_t;
using Bytes = std::vector<Byte>;
using Run = bool (*)(const Byte *, std::size_t, const Byte *, std::size_t, Word, Word *);
constexpr std::array<Byte, 3> tags{0, 2, 255};

static void append_u32(Bytes &out, unsigned value) {
    for (int shift = 24; shift >= 0; shift -= 8) out.push_back(Byte(value >> shift));
}
static unsigned expected(Byte tag, unsigned key, unsigned flags) {
    using Tuple = std::pair<Byte, unsigned>;
    const Tuple target{tag, key};
    std::optional<Tuple> best;
    for (unsigned rank = 0; rank < 64; ++rank) {
        const Tuple item{tags[rank % 3], 3 * rank};
        bool eligible = flags < 2 ? (flags & 1 ? item > target : item >= target)
                                  : (flags & 1 ? item < target : item <= target);
        if (eligible && (!best || (flags < 2 ? item < *best : item > *best))) best = item;
    }
    return best ? best->second / 3 + 1 : 0;
}
bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    const bool mixed = settings.shape == "short-mixed" || settings.shape == "long-mixed";
    const unsigned common = settings.shape == "long-mixed" || settings.shape == "long-ordered" ? 64 : 0;
    require(mixed || settings.shape == "short-ordered" || settings.shape == "long-ordered", "unknown packed bounds shape");
    auto run = reinterpret_cast<Run>(symbol);
    Bytes rows, queries;
    std::array<unsigned, 64> ids;
    for (unsigned i = 0; i < 64; ++i) {
        const unsigned rank = i % 2 ? 63 - i / 2 : i / 2;
        rows.insert(rows.end(), {tags[rank % 3], Byte(common + 4), 4});
        rows.insert(rows.end(), common, 0xa3);
        append_u32(rows, 3 * rank); append_u32(rows, rank + 1);
        const unsigned query_rank = mixed ? (i * 2654435761u + 109) & 63 : i;
        const Byte tag = i == 63 ? 1 : tags[query_rank % 3];
        const unsigned code = 3 * query_rank + i % 3, flags = i % 4;
        queries.insert(queries.end(), {tag, Byte(flags), Byte(common + 4)});
        queries.insert(queries.end(), common, 0xa3); append_u32(queries, code);
        ids[i] = expected(tag, code, flags);
    }
    Word want = 7, got = 0;
    for (int pass = 0; pass < 4; ++pass) for (auto id : ids) want = 33 * want + id;
    require(run(rows.data(), rows.size(), queries.data(), queries.size(), 4, &got) && got == want, "composite bound digest");
    require(run(nullptr, 0, nullptr, 0, 4, &got) && got == 7, "empty packed tree");
    got = UINT64_MAX;
    require(!run(rows.data(), rows.size() - 1, queries.data(), queries.size(), 1, &got)
         && !run(rows.data(), rows.size(), queries.data(), queries.size() - 1, 1, &got)
         && got == UINT64_MAX, "truncated composite key or row published a digest");
    return measure(settings, [&](Word) { return run(rows.data(), rows.size(), queries.data(), queries.size(), 4, &got) ? got : 0; });
}
