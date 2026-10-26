#include <algorithm>
#include <cstdint>
#include <memory>
#include <vector>

namespace {
using Word = std::uint64_t;
Word rank(Word i, Word mode) {
    switch (mode) { case 0: return i; case 1: return i/8; case 2: return 0; default: return i & 1; }
}
struct Key {
    std::unique_ptr<Word[]> data;
    std::size_t len;
    explicit Key(Word r) : data(new Word[2]{r,r ^ 90}), len(2) {}
    bool operator==(const Key& b) const {
        return len == b.len && std::equal(data.get(), data.get()+len, b.data.get());
    }
};
}
extern "C" bool run_dedup_words(Word n, Word mode, Word *out) {
    std::vector<Word> items;
    items.reserve(n);
    for (Word i = 0; i < n; ++i) items.push_back(rank(i, mode));
    items.erase(std::unique(items.begin(), items.end()), items.end());
    Word h = items.size();
    while (!items.empty()) { h = h*33 + items.back(); items.pop_back(); }
    *out = h;
    return true;
}
extern "C" bool run_dedup_owners(Word n, Word mode, Word *out) {
    std::vector<Key> items;
    items.reserve(n);
    for (Word i = 0; i < n; ++i) items.emplace_back(rank(i, mode));
    items.erase(std::unique(items.begin(), items.end()), items.end());
    Word h = items.size();
    while (!items.empty()) {
        auto& v = items.back();
        h = (h*33 + v.data[0])*33 + v.data[1];
        items.pop_back();
    }
    *out = h;
    return true;
}
