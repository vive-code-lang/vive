#include <cstdint>
#include <map>
#include <memory>
#include <utility>

using Word = std::uint64_t;

#ifdef OWNING
struct Item {
    Word rank;
    std::unique_ptr<Word> payload;
    bool operator<(const Item& other) const { return rank < other.rank; }
};
static Item make(Word rank, Word offset) { return {rank, std::make_unique<Word>(rank + offset)}; }
static void fold(Word& digest, const Item& item) {
    digest = (digest * 33 + item.rank) * 33 + *item.payload;
}
#else
using Item = Word;
static Item make(Word rank, Word offset) { return rank + offset; }
static void fold(Word& digest, Item value) { digest = digest * 33 + value; }
#endif

using Tree = std::map<Item, Item>;

#ifdef OUTLINED
extern "C" __attribute__((noinline)) void xatu_split_region(Tree& lower, Tree& upper, const Item& query)
#else
static inline void xatu_split_region(Tree& lower, Tree& upper, const Item& query)
#endif
{
    for (auto it = lower.lower_bound(query); it != lower.end();) {
        upper.insert(upper.end(), lower.extract(it++));
    }
}

static void drain(Tree& tree, Word& digest) {
    while (!tree.empty()) {
        auto pair = tree.extract(tree.begin());
        fold(digest, pair.key());
        fold(digest, pair.mapped());
    }
}

extern "C" bool cpp_btree_work(Word n, Word pivot, Word shape, Word reverse, Word* output) {
    Tree lower, upper;
    for (Word i = 0; i < n; ++i) {
        Word index = shape == 0 ? i : shape == 1 ? n - 1 - i : (31 * i + 17) % n;
        Word rank = 2 * index + 1;
#ifdef OWNING
        auto inserted = lower.emplace(make(rank, 1000000), make(rank, 2000000));
#else
        auto inserted = lower.emplace(rank, make(rank, 2000000));
#endif
        if (!inserted.second) return false;
    }
    Word h = 7;
#ifdef OWNING
    {
        auto query = make(pivot, 3000000);
        xatu_split_region(lower, upper, query);
        fold(h, query);
    }
#else
    xatu_split_region(lower, upper, pivot);
#endif
    if (reverse) lower.swap(upper);
    drain(lower, h);
    h = h * 33 + 0xfeed;
    drain(upper, h);
    *output = h;
    return true;
}
