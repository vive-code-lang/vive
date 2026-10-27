#include <cstdint>
#include <unordered_map>

using Word = std::uint64_t;

extern "C" Word cpp_map_hash(Word key) {
    Word h = (14695981039346656037ull ^ key) * 1099511628211ull;
    h = (h ^ (h >> 30)) * 13787848793156543929ull;
    h = (h ^ (h >> 27)) * 10723151780598845931ull;
    return h ^ (h >> 31);
}

struct WordHash {
    std::size_t operator()(Word key) const noexcept { return cpp_map_hash(key); }
};

extern "C" bool cpp_map(Word n, Word sparse, Word passes, Word, Word* out) {
    std::unordered_map<Word, Word, WordHash> table;
    table.reserve(sparse ? 8*n : n);
    for (Word i=0; i<n; ++i) {
        Word key=i*2654435761ull+109;
        table.emplace(key,key^90);
    }
    if (sparse) {
        for (Word i=0; i<n; ++i) {
            if (i%4 && table.erase(i*2654435761ull+109)!=1) return false;
        }
    }
    Word digest=7;
    for (Word pass=0; pass<passes; ++pass) {
        Word left=table.size();
        for (const auto& [key,value]:table) digest+=key*33+value+--left;
    }
    *out=digest;
    return true;
}
