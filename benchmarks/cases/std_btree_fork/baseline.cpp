// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <cstdint>
#include <memory>
#include <set>
using Word = std::uint64_t;
struct Key {
    Word rank;
    std::unique_ptr<Word> payload;
    bool operator<(const Key &other) const { return rank < other.rank; }
};
using Set = std::set<Key>;
struct Union {
    Set::const_iterator left, left_end, right, right_end;
    const Key *next() {
        if (left == left_end) return right == right_end ? nullptr : &*right++;
        if (right == right_end || *left < *right) return &*left++;
        if (*right < *left) return &*right++;
        ++right;
        return &*left++;
    }
};
static Word fold(Word h, const Key &k) { return (h * 33 + k.rank) * 33 + *k.payload; }
extern "C" bool cpp_std_btree_fork(Word n, Word mode, Word *out) {
    if (mode > 1) return false;
    Set a, b;
    for (Word i = n; i > 0; --i) {
        const Word rank = 2 * (i - 1);
        a.insert({rank, std::make_unique<Word>(3 * rank + 1)});
    }
    for (Word i = 0; i < n; ++i) {
        const Word rank = 2 * i + (mode == 0);
        b.insert({rank, std::make_unique<Word>(3 * rank + 2)});
    }
    Union pos{a.begin(), a.end(), b.begin(), b.end()};
    Word h = 7;
    if (mode == 0) {
        auto copy = pos;
        auto held = copy.next();
        if (held) h = fold(h, *held);
        h = h * 33 + 61;
        while (auto key = pos.next()) h = fold(h, *key);
        h = h * 33 + 62;
        while (auto key = copy.next()) h = fold(h, *key);
        if (held) h = fold(h, *held);
    } else {
        while (auto held = pos.next()) {
            h = fold(h, *held);
            auto copy = pos;
            for (int j = 0; j < 8; ++j) {
                auto key = copy.next();
                if (!key) break;
                h = fold(h, *key);
            }
            h = fold(h, *held);
        }
    }
    while (!b.empty()) b.erase(b.begin());
    while (!a.empty()) a.erase(a.begin());
    *out = h;
    return true;
}
