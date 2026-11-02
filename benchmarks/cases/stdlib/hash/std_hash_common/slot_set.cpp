#include "tables.hpp"
using namespace hash_bench;

extern "C" bool cpp_set(Word n, Word sparse, Word passes, Word, Word *out) {
    SetTable<Word> set;
    set.reserve(sparse ? 8 * n : n);
    for (Word i = 0; i < n; ++i) set.put(i * 2654435761ULL + 109);
    if (sparse)
        for (Word i = 0; i < n; ++i)
            if (i % 4) set.remove(i * 2654435761ULL + 109);
    Word result = 7;
    for (Word pass = 0; pass < passes; ++pass) {
        Word remaining = set.size();
        for (Word key : set) result += key + --remaining;
    }
    *out = result;
    return true;
}
