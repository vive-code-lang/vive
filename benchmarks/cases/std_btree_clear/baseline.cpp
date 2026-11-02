#include <array>
#include <cstdint>
#include <map>
#include <memory>

using Word = std::uint64_t;
using Payload = std::array<Word, 2>;

extern "C" bool cpp_std_btree_clear(Word n, Word, Word *result) {
    std::map<Word, std::unique_ptr<Payload>> tree;
    auto insert = [&](Word k) { tree.emplace(k, std::make_unique<Payload>(Payload{k, k ^ 90})); };
    for (Word i = 0; i < n; ++i) {
        const Word rank = i % 2 == 0 ? i / 2 : n - 1 - i / 2;
        insert(rank + 1 == n ? UINT64_MAX : 3 * rank);
    }
    Word h = 7;
    for (Word round = 0; round <= 4; ++round) {
        h = h * 33 + tree.size();
        if (round == 4) break;
        tree.clear();
        for (Word i = 0; i < n; ++i) insert(round * 65537 + n - i);
    }
    *result = h;
    return true;
}
