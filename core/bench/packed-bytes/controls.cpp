#include <algorithm>
#include <compare>
#include <cstdint>
#include <map>
#include <utility>
#include <vector>

namespace {
using Word = std::uint64_t;
using Key = std::vector<std::uint8_t>;
Word fold(Word h, Word x) { return h*33 + x; }
Word fold_key(Word h, const Key& key) {
    h = fold(h, key.size());
    for (auto b : key) h = fold(h, b);
    return h;
}
bool starts_with(const Key& k, const Key& p) {
    return p.size() <= k.size() && std::equal(p.begin(), p.end(), k.begin());
}
}
extern "C" bool vive_packed_pair(const std::uint8_t *src, std::size_t len, Word a, Word an,
                            Word b, Word bn, Word *out) {
    if (a > len || an > len-a || b > len || bn > len-b) return false;
    Key x(src+a,src+a+an), y(src+b,src+b+bn);
    auto order = x <=> y;
    Word h = (order >= 0) + (order > 0);
    h = fold(fold(h, starts_with(x,y)), starts_with(y,x));
    *out = fold_key(fold_key(h,x),y);
    return true;
}
extern "C" bool vive_packed_index(const std::uint8_t *src, std::size_t len, const std::uint8_t *prefix,
                             std::size_t plen, Word limit, Word *out) {
    std::map<Key,Word> tree;
    Word id = 0;
    for (std::size_t pos = 0; pos < len; ++id) {
        auto n = src[pos++];
        if (n > len-pos) return false;
        tree.try_emplace(Key(src+pos,src+pos+n),id);
        pos += n;
    }
    Key query(prefix,prefix+plen);
    Word h = 1, count = 0;
    for (auto it = tree.lower_bound(query); count < limit && it != tree.end(); ++it) {
        if (!starts_with(it->first,query)) break;
        h = fold(fold_key(h,it->first),it->second);
        ++count;
    }
    *out = fold(h,count);
    return true;
}
