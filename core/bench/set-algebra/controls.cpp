#include <algorithm>
#include <cstdint>
#include <memory>
#include <unordered_set>

namespace {
using Word = std::uint64_t;
struct Key {
    std::unique_ptr<Word[]> data;
    std::size_t len;
    explicit Key(Word i) : data(new Word[2]{i,i ^ 90}), len(2) {}
    bool operator==(const Key& b) const {
        return len == b.len && std::equal(data.get(),data.get()+len,b.data.get());
    }
};
struct Hash {
    std::size_t operator()(const Key& k) const noexcept {
        Word h = (14695981039346656037ull ^ k.len) * 1099511628211ull;
        for (std::size_t i=0; i<k.len; ++i) h = (h ^ k.data[i])*1099511628211ull;
        h = (h ^ (h >> 30))*13787848793156543929ull;
        h = (h ^ (h >> 27))*10723151780598845931ull;
        return h ^ (h >> 31);
    }
};
using Set = std::unordered_set<Key,Hash>;
Set fill(Word n, Word start) {
    Set items;
    items.reserve(n);
    for (Word i=0; i<n; ++i) items.emplace(((i*2654435761 + 109) & (n-1))+start);
    return items;
}
}
extern "C" bool run_algebra_owners(Word n, Word mode, Word *out) {
    Set a = fill(n,0), b = fill(n,mode & 4 ? n-n/8 : n/8);
    Word op = mode & 3, sum = 0, bits = 0, count = 0;
    auto visit = [&](const Key& k) {
        Word score = k.data[0]*257 + k.data[1];
        sum += score;
        bits ^= score;
        ++count;
    };
    for (const Key& k : a) if (op == 0 || b.contains(k) == (op == 1)) visit(k);
    if (op == 0 || op == 3) for (const Key& k : b) if (!a.contains(k)) visit(k);
    *out = (sum*33 + bits)*33 + count;
    return true;
}
