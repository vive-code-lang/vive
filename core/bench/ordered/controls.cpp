#include <cstdint>
#include <map>
#include <memory>
#include <set>

namespace {
using Word = std::uint64_t;
Word index(Word n, Word mode, Word i) {
    return mode ? (i * 2654435761 + 109) & (n - 1) : i;
}
Word fold(Word h, Word x) { return h * 33 + x; }

struct Payload {
    std::unique_ptr<Word[]> words;
    std::size_t size;
    explicit Payload(Word id) : words(new Word[2]{id, id ^ 90}), size(2) {}
};

using Map = std::map<Word, Payload>;

Word observe(Word h, Word key, const Payload& data) {
    return fold(fold(fold(h, key), data.words[0]), data.words[1]);
}
Word scan(Map& tree, Word start, Word limit, Word h) {
    auto i = tree.lower_bound(start);
    for (Word count = 0; i != tree.end() && count < limit; ++i, ++count) {
        h = observe(h, i->first, i->second);
        i->second.words[1] ^= 7;
    }
    return h;
}
}

extern "C" bool run_ordered_map(Word n, Word mode, Word *out) {
    Map tree;
    Word h = 0;
    for (Word i = 0; i < n; ++i) {
        if (!tree.try_emplace(index(n, mode, i), Payload(i)).second) return false;
    }
    for (Word i = 0; i < n/2; ++i) {
        Word key = index(n, mode, i);
        Payload data(n+i);
        if (tree.try_emplace(key, std::move(data)).second) return false;
        h = observe(h, key, data);
    }
    for (Word i = 0; i < n; ++i)
        h = fold(h, tree.contains(index(n, mode, i) + (i & 1) * n));
    for (Word i = 0; i < n; i += 127) h = scan(tree, index(n, mode, i), 16, h);
    h = scan(tree, 0, n, h);
    for (Word i = 0; i < n/2; ++i) {
        auto item = tree.extract(2 * index(n/2, mode, i));
        if (item.empty()) return false;
        h = observe(h, item.key(), item.mapped());
    }
    if (tree.size() != n-n/2) return false;
    while (!tree.empty()) {
        auto item = tree.extract(tree.begin());
        h = observe(h, item.key(), item.mapped());
    }
    *out = h;
    return true;
}

extern "C" bool run_ordered_set(Word n, Word mode, Word *out) {
    std::set<Word> set;
    Word h = 0;
    for (Word i = 0; i < n; ++i)
        if (!set.insert(index(n, mode, i)).second) return false;
    for (Word i = 0; i < n/2; ++i) {
        Word key = index(n, mode, i);
        if (set.insert(key).second) return false;
        h = fold(h, key);
    }
    for (Word i = 0; i < n; ++i)
        h = fold(h, set.contains(index(n, mode, i) + (i & 1) * n));
    for (Word i = 0; i < n/2; ++i) {
        auto item = set.extract(2 * index(n/2, mode, i));
        if (item.empty()) return false;
        h = fold(h, item.value());
    }
    if (set.size() != n-n/2) return false;
    while (!set.empty()) {
        auto item = set.extract(set.begin());
        h = fold(h, item.value());
    }
    *out = h;
    return true;
}
