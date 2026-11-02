#include <cstdint>
#include <map>

using Word = std::uint64_t;
extern "C" void tree_start(), tree_stop();

template<bool Entry>
static bool measure(Word n, Word count, Word mode, Word *out) {
    std::map<Word, Word> tree;
    for (Word i = 0; i < n; ++i) {
        Word key = 2 * (i % 2 ? n - 1 - i / 2 : i / 2);
        tree.emplace(key, key + 11);
    }
    Word h = 7;
    tree_start();
    for (Word i = 0; i < count; ++i) {
        Word key = 2 * i + (mode == 0 ? 0 : mode == 1 ? 1 : i & 1);
        Word observed = 0;
        if constexpr (Entry) {
            auto node = tree.extract(key);
            if (node) observed = node.key() ^ node.mapped();
        } else {
            auto at = tree.find(key);
            if (at != tree.end()) {
                observed = key ^ at->second;
                tree.erase(at);
            }
        }
        h = h * 33 + observed;
    }
    tree_stop();
    for (auto [key, value] : tree) h = (h * 33 + key) * 33 + value;
    *out = h;
    return true;
}

extern "C" bool vive_measure_entry(Word n, Word count, Word mode, Word *out) {
    return measure<true>(n, count, mode, out);
}

extern "C" bool vive_measure_value(Word n, Word count, Word mode, Word *out) {
    return measure<false>(n, count, mode, out);
}
