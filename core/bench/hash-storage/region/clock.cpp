#include <cstdint>
#include <unordered_map>
#include <unordered_set>

extern "C" bool hash_bench_mark(std::uint64_t edge);

namespace {
using Word = std::uint64_t;

template<class Table, class Insert>
Word run(Word n, Word mode, Insert insert) {
    Table table;
    table.reserve(n);
    const Word first = mode == 4 ? 0 : mode == 3 ? n / 16 : n;
    const Word next = mode == 2 || mode == 3 ? first : 0;
    for (Word i = 0; i < first; ++i) insert(table, i);

    Word result = 7 * 33 + table.size();
    asm volatile("" : : "r"(&table) : "memory");
    hash_bench_mark(1);
    if (mode != 0) table.clear();
    asm volatile("" : : "r"(&table) : "memory");
    hash_bench_mark(0);
    result = result * 33 + table.size();

    for (Word i = 0; i < next; ++i) insert(table, i);
    result = result * 33 + table.size();
    // Standard unordered containers start at a maximum load factor of one.
    return result * 33 + (table.bucket_count() >= n);
}
}

extern "C" bool run_map_word(std::uint64_t n, std::uint64_t mode, std::uint64_t *out) {
    *out = run<std::unordered_map<Word, Word>>(n, mode, [](auto &table, Word i) {
        table.emplace(i, i ^ 90);
    });
    return true;
}

extern "C" bool run_set_word(std::uint64_t n, std::uint64_t mode, std::uint64_t *out) {
    *out = run<std::unordered_set<Word>>(n, mode, [](auto &table, Word i) {
        table.emplace(i);
    });
    return true;
}
