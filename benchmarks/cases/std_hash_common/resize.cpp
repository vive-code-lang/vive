#include "tables.hpp"
using namespace hash_bench;

template<class Table> static Word run(Word n, Word mode) {
    Table table;
    if (mode != 1) table.reserve(mode == 3 || mode == 4 ? 4 * n : n);
    if (mode == 1) table.reserve(n);
    for (Word i = 0; i < n; ++i) table.put(i);
    if (mode >= 2 && mode <= 4)
        for (Word i = 0; i < n; i += 2) table.remove(i);
    const Word live = table.size();
    Word expected = live;
    switch (mode) {
    case 2:
        expected += 2 * n;
        table.reserve(expected);
        break;
    case 3:
        table.rehash(live);
        break;
    case 4:
        expected = n;
        table.rehash(n);
        break;
    case 5:
        // C++ reserve takes a total and may shrink. Additional zero must retain backing.
        if (capacity(table) < live) table.reserve(live);
        break;
    case 6:
        // shrink_to never increases capacity.
        break;
    }
    return digest({live, capacity(table) >= expected, table.size()});
}

HASH_TABLE_ENTRY(run_map_word, MapTable<Word>)
HASH_TABLE_ENTRY(run_set_word, SetTable<Word>)
HASH_TABLE_ENTRY(run_map_owner, MapTable<Owner>)
HASH_TABLE_ENTRY(run_set_owner, SetTable<Owner>)
