#include "../owned-collections/word_hash.h"
#include <deque>
#include <memory>
#include <span>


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
    std::deque<decltype(make(0))> q;
    for (Word i = 0; i < n; ++i) q.push_back(make(i * 2654435761 + 109));
    if (mode != 0) {
        for (Word i = 0; i < n / 4; ++i) {
            auto x = std::move(q.front());
            q.pop_front();
            q.push_back(std::move(x));
        }
    }
    Word h = 7;
    for (Word i = 0; i < (mode >= 4 ? n / 4 : n); ++i) {
        bool back = mode == 3 || (mode != 2 && (i & 1));
        auto x = std::move(back ? q.back() : q.front());
        if (back) q.pop_back(); else q.pop_front();
        h = h * 33 + fingerprint(x);
    }
    h = h * 33 + q.size();
    if (mode == 5) {
        while (!q.empty()) {
            auto x = std::move(q.back());
            q.pop_back();
            h = h * 33 + fingerprint(x);
        }
    }
    return h;
}
}
extern "C" bool run_ring_words(Word n, Word mode, Word *out) {
    *out = walk(n, mode, [](Word i) { return i; });
    return true;
}
extern "C" bool run_ring_owners(Word n, Word mode, Word *out) {
    *out = walk(n, mode, [](Word i) { return Owned{std::unique_ptr<Word[]>(new Word[2]{i, i ^ 90}), 2}; });
    return true;
}
