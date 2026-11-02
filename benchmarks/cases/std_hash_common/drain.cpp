#include "tables.hpp"
using namespace hash_bench;

template<class Table> static Word run(Word n, Word mode) {
    Table table;
    table.reserve(n);
    const bool holes = mode == 5;
    if (mode != 6)
        for (Word i = 0; i < n; ++i) table.put(i);
    if (holes)
        for (Word i = 0; i < n; i += 2) table.remove(i);
    const Word old = table.size();
    const Word limit = mode == 3 ? 16 : mode == 4 ? n / 2 : mode == 2 || holes ? n : 0;
    Word read = 0, sum = 0;
    bool valid = true;
    if (mode != 0) {
        for (auto it = table.begin(); it != table.end() && read < limit; ++read) {
            const auto [key, matches_payload] = Table::observe(*it);
            valid &= matches_payload && key < n && (!holes || (key & 1));
            sum += key;
            it = table.erase(it);
        }
        valid &= table.size() == old - read;
        table.clear();
    }
    if (holes)
        for (Word i = 0; i < n / 2; ++i) table.put(i);
    return digest({old, read, valid && capacity(table) >= n, mode == 2 || holes ? sum : 0, table.size()});
}

HASH_TABLE_ENTRY(run_map_word, MapTable<Word>)
HASH_TABLE_ENTRY(run_set_word, SetTable<Word>)
HASH_TABLE_ENTRY(run_map_owner, MapTable<Owner>)
HASH_TABLE_ENTRY(run_set_owner, SetTable<Owner>)
