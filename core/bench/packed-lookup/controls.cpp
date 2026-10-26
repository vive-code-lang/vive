#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstring>
#include <memory>
#include <span>
#include <unordered_map>
#include <unordered_set>
#include <vector>

using Word = std::uint64_t;
using Byte = std::uint8_t;
using View = std::span<const Byte>;
using Key = std::vector<Byte>;

struct PackedHash {
    using is_transparent = void;
    std::size_t operator()(View data) const {
        auto fold = [](Word h, Word x) { return (h ^ x) * UINT64_C(1099511628211); };
        Word h = fold(UINT64_C(14695981039346656037), (data.size() + 7) / 8);
        std::size_t i = 0;
        for (; data.size() - i >= 8; i += 8) {
            Word w;
            std::memcpy(&w, data.data() + i, sizeof w);
            if constexpr (std::endian::native == std::endian::little) w = __builtin_bswap64(w);
            h = fold(h, w);
        }
        if (i < data.size()) {
            Word w = 0;
            for (std::size_t j = 0; i + j < data.size(); ++j) w |= Word(data[i+j]) << (56 - 8*j);
            h = fold(h, w);
        }
        h = fold(h, data.size());
        h = (h ^ (h >> 30)) * UINT64_C(13787848793156543929);
        h = (h ^ (h >> 27)) * UINT64_C(10723151780598845931);
        return h ^ (h >> 31);
    }
};
struct Equal {
    using is_transparent = void;
    bool operator()(View a, View b) const { return std::ranges::equal(a, b); }
};

extern "C" Word cpp_lookup_hash(const Byte *data, std::size_t len) { return PackedHash{}({data,len}); }

static View next(View &wire) {
    auto n = wire.front();
    auto key = wire.subspan(1, n);
    wire = wire.subspan(1 + n);
    return key;
}
static Word add(Word h, Word x) { return h * 33 + x; }
static Word ends(Word h, View key) {
    h = add(h, key.size());
    return key.empty() ? h : add(add(h, key.front()), key.back());
}

extern "C" bool vive_packed_map(const Byte *keys, std::size_t n, const Byte *queries, std::size_t qn,
                                Word reserve, Word *out) {
    std::unordered_map<Key, std::unique_ptr<std::array<Word,2>>, PackedHash, Equal> map;
    map.reserve(reserve);
    View input{keys,n}, reads{queries,qn};
    for (Word i = 0; !input.empty(); ++i) {
        auto key = next(input);
        map.try_emplace(Key(key.begin(),key.end()), std::make_unique<std::array<Word,2>>(
            std::array<Word,2>{i,i ^ 90}));
    }
    Word h = 1;
    while (!reads.empty()) {
        auto it = map.find(next(reads));
        if (it == map.end()) h = add(h,31);
        else h = add(add(ends(h,it->first),(*it->second)[0]),(*it->second)[1]);
    }
    *out = h;
    return true;
}

extern "C" bool vive_packed_set(const Byte *keys, std::size_t n, const Byte *queries, std::size_t qn,
                                Word reserve, Word *out) {
    std::unordered_set<Key, PackedHash, Equal> set;
    set.reserve(reserve);
    View input{keys,n}, reads{queries,qn};
    while (!input.empty()) {
        auto key = next(input);
        set.emplace(key.begin(),key.end());
    }
    Word h = 1;
    while (!reads.empty()) {
        auto it = set.find(next(reads));
        h = it == set.end() ? add(h,31) : ends(h,*it);
    }
    *out = h;
    return true;
}
