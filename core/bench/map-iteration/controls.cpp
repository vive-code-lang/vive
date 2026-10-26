#include <cstdint>
#include <memory>
#include <span>
#include <unordered_map>
#include "../owned-collections/word_hash.h"

namespace {
using Word = std::uint64_t;
struct WordHash {
    std::size_t operator()(Word x) const {
        Word h = (14695981039346656037ull ^ x) * 1099511628211ull;
        h = (h ^ (h >> 30)) * 13787848793156543929ull;
        h = (h ^ (h >> 27)) * 10723151780598845931ull;
        return h ^ (h >> 31);
    }
};
struct Pair {
    std::unique_ptr<Word[]> data;
    std::size_t len;
};
template<class Make, class Inspect>
bool walk(Word n, Word mode, Word *out, Make make, Inspect inspect) {
    std::unordered_map<Word, decltype(make(0)), WordHash> map;
    map.reserve(mode < 2 ? n : 8 * n);
    for (Word i = 0; i < n; ++i) map.try_emplace(i * 2654435761 + 109, make(i));
    Word sum = 0;
    if (!(mode & 1)) {
        for (const auto& [k, v] : map) sum += (k + 1) * inspect(v);
    } else {
        while (!map.empty()) {
            auto node = map.extract(map.begin());
            sum += (node.key() + 1) * inspect(node.mapped());
        }
    }
    *out = sum;
    return true;
}
}
extern "C" bool run_iter_words(Word n, Word mode, Word *out) {
    return walk(n, mode, out, [](Word i){ return i; }, WordHash{});
}
extern "C" bool run_iter_owners(Word n, Word mode, Word *out) {
    return walk(n, mode, out, [](Word i){ return Pair{std::unique_ptr<Word[]>(new Word[2]{i,i ^ 90}),2}; },
                [](const Pair& p){ return OwnerHash{}(std::span<const Word>(p.data.get(),p.len)); });
}
