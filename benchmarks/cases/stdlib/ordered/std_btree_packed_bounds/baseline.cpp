// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "ranges.hpp"
#include <map>
#include <vector>
using namespace video;
using Bytes = std::vector<byte>;
using Key = std::pair<byte, Bytes>;
struct Reader {
    const byte *data;
    size_t remaining;
    bool take(size_t n, Bytes &bytes) {
        if (n > remaining) return false;
        bytes.assign(data, data + n);
        data += n; remaining -= n;
        return true;
    }
};
extern "C" bool cpp_std_btree_packed_bounds(const byte *rows, size_t nr, const byte *queries, size_t nq, word passes, word *result_word) {
    if (!admitted(read(rows, nr), read(queries, nq), result(result_word))) return false;
    std::map<Key, Bytes> tree;
    for (Reader r{rows, nr}; r.remaining;) {
        if (r.remaining < 3) return false;
        auto tag = r.data[0], nk = r.data[1], nv = r.data[2];
        r.data += 3; r.remaining -= 3;
        Bytes key, value;
        if (!r.take(nk, key) || !r.take(nv, value)) return false;
        tree.insert_or_assign({tag, std::move(key)}, std::move(value));
    }
    word h = 7;
    for (word pass = 0; pass < passes; ++pass) {
        for (Reader q{queries, nq}; q.remaining;) {
            if (q.remaining < 3) return false;
            auto tag = q.data[0], flags = q.data[1], nk = q.data[2];
            q.data += 3; q.remaining -= 3;
            Key key{tag, {}};
            if (!q.take(nk, key.second)) return false;
            const bool reverse = (flags >> 1) != 0;
            auto found = reverse != bool(flags & 1) ? tree.upper_bound(key) : tree.lower_bound(key);
            h *= 33;
            if (reverse) {
                if (found == tree.begin()) continue;
                --found;
            } else if (found == tree.end()) continue;
            const auto &v = found->second;
            if (v.size() < 4) return false;
            h += (word(v[0]) << 24) | (word(v[1]) << 16) | (word(v[2]) << 8) | v[3];
        }
    }
    *result_word = h;
    return true;
}
