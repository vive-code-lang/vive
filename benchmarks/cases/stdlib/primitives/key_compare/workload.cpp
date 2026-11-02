// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <array>
#include <random>

namespace {
using Byte = std::uint8_t;
using Word = std::uint64_t;
using Compare = bool (*)(const Byte *, std::size_t, const Byte *, std::size_t, Word *);
using DocID = std::array<Byte, 40>;
struct Pair { DocID left, right; };

// Public IDs returned in the retained original Rust cursor trace.
constexpr std::array<std::string_view, 11> ids = {
    "bae-0ef78e9e-6367-5d38-987e-3d148fe50a7e",
    "bae-3c2c7356-6593-5a91-898f-df71b328e081",
    "bae-4b79214b-b636-5876-8563-b4c9e5bdcb5f",
    "bae-711eb017-cc8f-546f-a9cc-37ee47a22281",
    "bae-72e48b78-6449-5ea1-81bd-3ccdd4d0e49a",
    "bae-8e80393a-f525-5a48-a249-81d86a08cfd8",
    "bae-8ef22e93-56be-56fc-a27e-3592fc60bd18",
    "bae-92c54243-b323-5f0a-8312-1c4593bd8a9c",
    "bae-a88fd69e-bdcd-50b6-81fa-2eca8d180965",
    "bae-f5e947e0-1a24-55b6-a072-d0ac227648c6",
    "bae-f99dda1e-a3ef-50ad-8a9f-0aea28e2e478",
};

void verify(Compare compare, const Byte *left, std::size_t left_size,
            const Byte *right, std::size_t right_size, Word expected) {
    Word order = UINT64_MAX;
    bench::require(compare(left, left_size, right, right_size, &order) && order == expected,
                   "incorrect unsigned byte order");
}

void check_boundary(Compare compare) {
    const Byte bytes[] = {0x7f, 0, 0xff};
    verify(compare, nullptr, 0, nullptr, 0, 1);
    verify(compare, bytes, 1, bytes, 2, 0);
    verify(compare, bytes, 2, bytes, 1, 2);
    verify(compare, bytes, 3, bytes, 3, 1);
    verify(compare, bytes + 1, 2, bytes, 2, 0);
    verify(compare, bytes + 2, 1, bytes, 1, 2);

    Word result = UINT64_MAX;
    const Byte *output_bytes = reinterpret_cast<const Byte *>(&result);
    bench::require(!compare(nullptr, 1, bytes, 3, &result) &&
                   !compare(bytes, 3, nullptr, 1, &result) &&
                   !compare(bytes, SIZE_MAX, nullptr, 0, &result) &&
                   !compare(bytes, 3, bytes, 3, nullptr) &&
                   !compare(output_bytes, 1, bytes, 3, &result) &&
                   !compare(bytes, 3, output_bytes + sizeof(result) - 1, 1, &result) &&
                   result == UINT64_MAX, "invalid byte view or result accepted");
}
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    auto compare = reinterpret_cast<Compare>(symbol);
    check_boundary(compare);
    const bool early = settings.shape == "early", late = settings.shape == "late";
    require(early || late || settings.shape == "equal", "unknown DocID comparison shape");
    std::array<Pair, 128> pairs;
    for (std::size_t i = 0; i < pairs.size(); ++i) {
        const auto a = i % ids.size();
        const auto b = early ? (a + 1 + (i / ids.size()) % (ids.size() - 1)) % ids.size() : a;
        Pair &pair = pairs[i];
        std::copy(ids[a].begin(), ids[a].end(), pair.left.begin());
        std::copy(ids[b].begin(), ids[b].end(), pair.right.begin());
        if (late) {
            pair.left.back() = i % 2 == 0 ? '0' : 'f';
            pair.right.back() = i % 2 == 0 ? 'f' : '0';
        }
        const auto originals = pair;
        // Compare individual bytes in address order, independently of memcmp and word reads.
        auto differing = std::mismatch(pair.left.begin(), pair.left.end(), pair.right.begin());
        const Word expected = differing.first == pair.left.end() ? 1 :
                              (*differing.first < *differing.second ? 0 : 2);
        verify(compare, pair.left.data(), pair.left.size(), pair.right.data(), pair.right.size(), expected);
        require(pair.left == originals.left && pair.right == originals.right, "borrowed DocID changed");
    }
    std::shuffle(pairs.begin(), pairs.end(), std::mt19937_64(settings.seed));
    return measure(settings, [&](std::uint64_t i) {
        const auto &pair = pairs[i % pairs.size()];
        Word order = UINT64_MAX;
        compare(pair.left.data(), pair.left.size(), pair.right.data(), pair.right.size(), &order);
        return order;
    });
}
