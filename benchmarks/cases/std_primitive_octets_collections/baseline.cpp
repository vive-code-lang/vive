#include "items.hpp"
#include <map>

using Byte = std::uint8_t;
using Word = std::uint64_t;

extern "C" bool cpp_std_primitive_octets_collections(const Byte *keys, std::size_t n,
    const Byte *queries, std::size_t q, Byte *frame, std::size_t cap, Word *written) {
    std::unordered_map<Byte,Word,Hash> hashed;
    hashed.reserve(n);
    std::map<Byte,Word> sorted;
    std::size_t at = 0;
    auto word = [&](Word v) { for (unsigned j=0;j<8;++j) frame[at++]=static_cast<Byte>(v>>(8*j)); };
    for (std::size_t i=0;i<n;++i) {
        const bool fresh_hash=hashed.emplace(keys[i],i).second, fresh_tree=sorted.emplace(keys[i],i).second;
        if (cap-at < 2) return false;
        frame[at++]=fresh_hash;
        frame[at++]=fresh_tree;
    }
    for (std::size_t i=0;i<q;++i) {
        if (cap-at < 16) return false;
        const auto h=hashed.find(queries[i]);
        const auto t=sorted.find(queries[i]);
        word(h==hashed.end() ? UINT64_MAX : h->second);
        word(t==sorted.end() ? UINT64_MAX : t->second);
    }
    while (!sorted.empty()) {
        if (cap-at < 9) return false;
        const auto item=sorted.extract(sorted.begin());
        frame[at++]=item.key();
        word(item.mapped());
    }
    *written=at;
    return true;
}
