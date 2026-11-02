#include "../owned-collections/word_hash.h"
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <memory>
#include <span>
#include <unordered_set>

namespace {
using Word = std::uint64_t;
struct Key {
    std::unique_ptr<Word[]> data;
    std::size_t len;
    explicit Key(Word i) : data(new Word[2]{i,i ^ 90}), len(2) {}
    bool operator==(const Key& other) const {
        return len == other.len && std::equal(data.get(), data.get()+len, other.data.get());
    }
};
struct Hash {
    std::size_t operator()(Word x) const {
        Word h = (14695981039346656037ull ^ x) * 1099511628211ull;
        h = (h ^ (h >> 30)) * 13787848793156543929ull;
        h = (h ^ (h >> 27)) * 10723151780598845931ull;
        return h ^ (h >> 31);
    }
    std::size_t operator()(const Key& key) const {
        return OwnerHash{}(std::span<const Word>(key.data.get(),key.len));
    }
};
template<class Make>
Word walk(Word n, Word mode, Make make) {
    std::unordered_set<decltype(make(0)), Hash> set;
    set.reserve(mode < 2 ? n : 8*n);
    auto key = [&](Word i) { return make(i * 2654435761 + 109); };
    for (Word i=0; i<n; ++i) set.insert(key(i));
    if (mode >= 2) {
        for (Word i=0; i<n; ++i)
            if ((i & 3) && set.extract(key(i)).empty()) std::abort();
    }
    Word sum = 0;
    if (!(mode & 1)) {
        for (const auto& k : set) sum += Hash{}(k);
    } else {
        while (!set.empty()) {
            auto item = set.extract(set.begin());
            sum += Hash{}(item.value());
        }
    }
    return sum;
}
}
extern "C" bool run_set_words(Word n, Word mode, Word *out) {
    *out=walk(n,mode,[](Word id){return id;}); return true;
}
extern "C" bool run_set_owners(Word n, Word mode, Word *out) {
    *out=walk(n,mode,[](Word id){return Key{id};}); return true;
}
