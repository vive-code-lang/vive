#include "../core/bench/owned-collections/word_hash.h"
#include <algorithm>
#include <memory>
#include <span>
#include <vector>

namespace {
using Word = std::uint64_t;
struct Owned {
    std::unique_ptr<Word[]> data;
    std::size_t len;
};
Word fingerprint(Word x) {
    Word h = (14695981039346656037ull ^ x) * 1099511628211ull;
    h = (h ^ (h >> 30)) * 13787848793156543929ull;
    h = (h ^ (h >> 27)) * 10723151780598845931ull;
    return h ^ (h >> 31);
}
Word fingerprint(const Owned &x) {
    return OwnerHash{}(std::span<const Word>(x.data.get(), x.len));
}
template<class Make>
Word walk(Word n, Word mode, Make make) {
    std::vector<decltype(make(0))> v;
    v.reserve(n);
    for (Word i = 0; i < n; ++i) v.push_back(make(i * 2654435761 + 109));
    Word h = 7, front = 0, back = n;
    for (Word i = 0; i < (mode >= 3 ? n / 4 : n); ++i) {
        bool reverse = mode == 1 || (mode >= 2 && (i & 1));
        auto x = std::move(v[reverse ? --back : front++]);
        h = h * 33 + fingerprint(x);
    }
    h = h * 33 + (back - front);
    if (mode == 4) {
        if (front != 0) std::move(v.begin() + front, v.begin() + back, v.begin());
        v.resize(back - front);
        while (!v.empty()) {
            auto x = std::move(v.back());
            v.pop_back();
            h = h * 33 + fingerprint(x);
        }
    }
    return h;
}
}
extern "C" bool run_iter_words(Word n, Word mode, Word *out) {
    *out = walk(n, 1, [](Word i) { return i; });
    return true;
}
extern "C" bool run_iter_owners(Word n, Word mode, Word *out) {
    *out = walk(n, 1, [](Word i) { return Owned{std::unique_ptr<Word[]>(new Word[2]{i, i ^ 90}), 2}; });
    return true;
}
