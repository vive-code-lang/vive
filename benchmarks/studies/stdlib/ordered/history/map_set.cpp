#include <array>
#include <cstdint>
#include <limits>
#include <map>
#include <memory>
#include <set>

using Word = std::uint64_t;
using Payload = std::array<Word, 2>;

static Word alternate(Word n, Word i) {
    return i % 2 == 0 ? i / 2 : n - 1 - i / 2;
}

template <class Tree, class Insert>
static Word clear(Word n, Word mode, Insert insert) {
    const Word kind = mode % 8;
    const Word rounds[] = {0, 1, 1, 4, 2, 4};
    const Word refill = kind == 1 ? 0 : kind == 5 ? n / 16 : n;
    const auto key = [n](Word i) { return i + 1 == n ? std::numeric_limits<Word>::max() : 3 * i; };
    Tree tree;
    for (Word i = 0; i < n; ++i) insert(tree, key(alternate(n, i)));
    if (kind == 4) {
        for (Word i = 1; i < n; i += 3) tree.erase(key(i));
        for (Word i = 1; i < n; i += 6) insert(tree, 3 * i + 1);
    }
    Word h = 7;
    for (Word r = 0; ; ++r) {
        h = h * 33 + tree.size();
        if (r == rounds[kind]) return h;
        if (mode / 8 == 1) tree = Tree{};
        else tree.clear();
        for (Word i = 0; i < refill; ++i) insert(tree, r * 65537 + refill - i);
    }
}

extern "C" bool cpp_map_clear(Word n, Word mode, Word *out) {
    using Map = std::map<Word, std::unique_ptr<Payload>>;
    *out = clear<Map>(n, mode, [](Map &map, Word k) {
        map.insert_or_assign(k, std::make_unique<Payload>(Payload{k, k ^ 90}));
    });
    return true;
}

extern "C" bool cpp_set_clear(Word n, Word mode, Word *out) {
    using Set = std::set<Word>;
    *out = clear<Set>(n, mode, [](Set &set, Word k) { set.insert(k); });
    return true;
}

struct Job {
    Word rank;
    mutable std::unique_ptr<Word> payload;
    bool operator<(const Job &other) const { return rank < other.rank; }
    Word fold(Word h) const { return (h * 33 + rank) * 33 + *payload; }
};

extern "C" bool cpp_replace(Word n, Word mode, Word *out) {
    std::set<Job> tree;
    Word h = 7;
    for (Word i = 0; i < n; ++i) {
        const Word rank = alternate(n, i);
        tree.insert({rank, std::make_unique<Word>(rank + 100)});
    }
    const Word scenario = mode % 8;
    for (Word i = 0; scenario && i < n; ++i) {
        Word rank = (i * 2654435761 + 97) % n;
        if (scenario == 2) rank = n / 2;
        if (scenario == 3 || (scenario == 4 && i % 2)) rank = n + i;
        Job candidate{rank, std::make_unique<Word>(90000 + i)};
        if (mode >= 8) {
            {
                auto old = tree.extract(candidate);
                h = h * 33 + !old.empty();
                if (!old.empty()) h = old.value().fold(h);
            }
            tree.insert(std::move(candidate));
        } else {
            auto at = tree.lower_bound(candidate);
            const bool occupied = at != tree.end() && at->rank == rank;
            h = h * 33 + occupied;
            if (occupied) {
                h = at->fold(h);
                at->payload.swap(candidate.payload);
            } else {
                tree.insert(at, std::move(candidate));
            }
        }
    }
    while (!tree.empty()) {
        auto node = tree.extract(tree.begin());
        h = node.value().fold(h);
    }
    *out = h;
    return true;
}
