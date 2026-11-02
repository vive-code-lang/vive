#include "tables.hpp"
using namespace hash_bench;

template<class Item> static Word run(Word n, Word mode) {
    std::unordered_set<Item, Hash, Equal> table;
    table.reserve(mode == 6 ? n : 2 * n);
    for (Word i = 0; i < n; ++i) table.emplace(2 * i);
    Word result = 7;
    if (mode != 0) {
        for (Word i = 0; i < n; ++i) {
            Word key = 2 * i + 1;
            switch (mode) {
            case 1: key = 2 * i; break;
            case 2: key = 2 * ((i * 4099) & (n - 1)); break;
            case 4: key = 2 * i + (i & 1); break;
            case 5: key = 0; break;
            }
            Item offered(key);
            auto [position, inserted] = table.insert(std::move(offered));
            if (!inserted) {
                auto node = table.extract(position);
                std::swap(node.value(), offered);
                table.insert(std::move(node));
            }
            result = result * 33 + !inserted;
        }
    }
    return result * 33 + table.size();
}

HASH_TABLE_ENTRY(run_replace_word, Word)
HASH_TABLE_ENTRY(run_replace_owner, Owner)
