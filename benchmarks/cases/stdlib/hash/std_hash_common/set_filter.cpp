#include "tables.hpp"
#include <array>
using namespace hash_bench;

struct ThinOwner {
    std::unique_ptr<std::array<Word, 2>> data;
    explicit ThinOwner(Word id) : data(new std::array<Word, 2>{id, id ^ 90}) {}
    bool operator==(const ThinOwner &other) const noexcept { return *data == *other.data; }
};
static Word tag(const ThinOwner &key) { return (*key.data)[0]; }
struct ThinHash {
    std::size_t operator()(const ThinOwner &key) const noexcept {
        Word h = fold(UINT64_C(14695981039346656037), 2);
        for (Word word : *key.data) h = fold(h, word);
        return mix(h);
    }
};

template<class Table> static bool filter(Word n, Word reserve, Word mode, Word operation, Word *out) {
    Table table;
    table.reserve(reserve);
    for (Word i = 0; i < n; ++i) table.emplace(i);
    Word removed = 0;
    for (auto it = table.begin(); it != table.end();) {
        const Word id = tag(*it);
        if (mode == 0 || (mode == 2 && (id & 1))) { ++it; continue; }
        if (operation == 0) {
            removed += id + 1;
            it = table.erase(it);
        } else {
            auto node = table.extract(it++);
            removed += tag(node.value()) + 1;
        }
    }
    Word remaining = 0;
    for (const auto &key : table) remaining += tag(key) + 1;
    *out = removed * 33 + remaining;
    return true;
}

extern "C" bool filter_words(Word n, Word reserve, Word mode, Word op, Word *out) {
    return filter<SetTable<Word>>(n, reserve, mode, op, out);
}
extern "C" bool filter_owners(Word n, Word reserve, Word mode, Word op, Word *out) {
    return filter<SetTable<Owner>>(n, reserve, mode, op, out);
}
extern "C" bool filter_thin_owners(Word n, Word reserve, Word mode, Word op, Word *out) {
    return filter<std::unordered_set<ThinOwner, ThinHash>>(n, reserve, mode, op, out);
}
