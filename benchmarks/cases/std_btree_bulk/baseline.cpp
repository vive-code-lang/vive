#include <cstdint>
#include <map>

using Word = std::uint64_t;
using Map = std::map<Word, Word>;

static void drain(Map &tree, Word &h) {
    for (const auto &[key, value] : tree) h = (h * 33 + key) * 33 + value;
    tree.clear();
}

extern "C" bool cpp_std_btree_bulk(Word n, Word mode, Word *result) {
    Map left, right;
    for (Word i = 0; i < n; ++i) left.emplace(2*i, 2*i + 2000000);
    if (mode == 0) {
        for (auto it = left.lower_bound(n); it != left.end();)
            right.insert(left.extract(it++));
    } else {
        for (Word i = 0; i < n; ++i) {
            const Word key = 2*i + (mode == 1);
            right.emplace(key, key + 3000000);
        }
        left.merge(right);
        for (const auto &[key, value] : right) left.at(key) = value;
        right.clear();
    }
    Word h = 7;
    drain(left, h);
    h = h * 33 + 0xfeed;
    drain(right, h);
    *result = h;
    return true;
}
