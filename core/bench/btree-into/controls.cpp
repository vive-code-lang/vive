#include <array>
#include <cstdint>
#include <iterator>
#include <limits>
#include <map>
#include <memory>
#include <set>

using Word = std::uint64_t;
using Payload = std::array<Word, 2>;

static Word key(Word n, Word rank) {
    return rank + 1 == n ? std::numeric_limits<Word>::max() : 3 * rank;
}

template<class Insert, class Erase>
static void build(Word n, Word mode, Insert insert, Erase erase) {
    for (Word i = 0; i < n; ++i) {
        Word rank = i % 2 == 0 ? i / 2 : n - 1 - i / 2;
        insert(key(n, rank));
    }
    if (mode == 5) {
        for (Word i = 1; i < n; i += 3) erase(key(n, i));
        for (Word i = 1; i < n; i += 6) insert(3 * i + 1);
    }
}

template<class Tree, class Fold>
static Word consume(Tree &tree, Word n, Word mode, Fold fold) {
    Word h = 7, i = 0;
    for (;;) {
        h = h * 33 + tree.size();
        if (tree.empty()) break;
        if (mode == 4 && i == n / 4) {
            h = h * 33 + 17;
            while (!tree.empty()) tree.extract(tree.begin());
            break;
        }
        bool back = mode == 2 || (mode >= 3 && i % 2 != 0);
        auto node = tree.extract(back ? std::prev(tree.end()) : tree.begin());
        h = fold(h, node);
        ++i;
    }
    return h;
}

extern "C" bool run_map_into(Word n, Word mode, Word *out) {
    std::map<Word, std::unique_ptr<Payload>> tree;
    build(n, mode, [&](Word k) { tree.emplace(k, std::make_unique<Payload>(Payload{k, k ^ 90})); },
          [&](Word k) { tree.erase(k); });
    *out = mode == 0 ? 0 : consume(tree, n, mode, [](Word h, const auto &node) {
        const Payload &p = *node.mapped();
        return ((h * 33 + node.key()) * 33 + p[0]) * 33 + p[1];
    });
    return true;
}

extern "C" bool run_set_into(Word n, Word mode, Word *out) {
    std::set<Word> tree;
    build(n, mode, [&](Word k) { tree.insert(k); }, [&](Word k) { tree.erase(k); });
    *out = mode == 0 ? 0 : consume(tree, n, mode, [](Word h, const auto &node) {
        return h * 33 + node.value();
    });
    return true;
}
