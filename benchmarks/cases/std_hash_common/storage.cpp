#include "tables.hpp"
using namespace hash_bench;

#ifdef HASH_REGION
extern "C" bool hash_bench_mark(Word edge);
template<class Table> static void mark(Table &table, Word edge) {
    asm volatile("" : : "r"(&table) : "memory");
    hash_bench_mark(edge);
}
#else
template<class Table> static void mark(Table &, Word) {}
#endif

template<class Table> static Word run(Word n, Word mode) {
    Table table;
    table.reserve(n);
    const Word first = mode == 4 ? 0 : mode == 3 ? n / 16 : n;
    const Word refill = mode == 2 || mode == 3 ? first : 0;
    for (Word i = 0; i < first; ++i) table.put(i);
    const Word before = table.size();
    mark(table, 1);
    if (mode != 0) table.clear();
    mark(table, 0);
    const Word after = table.size();
    for (Word i = 0; i < refill; ++i) table.put(i);
    return digest({before, after, table.size(), capacity(table) >= n});
}

HASH_TABLE_ENTRY(run_map_word, MapTable<Word>)
HASH_TABLE_ENTRY(run_set_word, SetTable<Word>)
HASH_TABLE_ENTRY(run_map_owner, MapTable<Owner>)
HASH_TABLE_ENTRY(run_set_owner, SetTable<Owner>)
