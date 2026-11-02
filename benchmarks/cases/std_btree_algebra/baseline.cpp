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

static void insert(Set &set, Word rank, Word side) {
    set.insert({rank, std::make_unique<Word>(3 * rank + side)});
}

struct Observation {
    Word digest = 7;
    const Key *held = nullptr;
    void observe(const Key &key) {
        if (!held) held = &key;
        digest = (digest * 33 + key.rank) * 33 + *key.payload;
    }
    Word finish() {
        digest = digest * 33 + 225;
        if (held) observe(*held);
        return digest;
    }
};

extern "C" bool cpp_std_btree_algebra(Word n, Word mode, Word *result) {
    if (mode > 1) return false;
    Set a, b;
    for (Word i = n; i > 0; --i) insert(a, 2 * (i - 1), 1);
    const Word m = mode == 0 ? n : (n + 31) / 32;
    for (Word i = 0; i < m; ++i) insert(b, mode == 0 ? 2*i+1 : 64*i+2, 2);
    Observation output;
    if (mode == 0) {
        auto left = a.begin(), right = b.begin();
        while (left != a.end() || right != b.end()) {
            if (right == b.end() || (left != a.end() && *left < *right))
                output.observe(*left++);
            else
                output.observe(*right++);
        }
    } else {
        // The skewed stock iterator yields the small right set's resident.
        // The endpoint and merge paths yield the left resident.
        const bool from_right = m && m <= n / 16 &&
            a.begin()->rank != b.rbegin()->rank && a.rbegin()->rank != b.begin()->rank;
        for (const auto &key : b) {
            auto resident = a.find(key);
            if (resident != a.end()) output.observe(from_right ? key : *resident);
        }
    }
    *result = output.finish();
    return true;
}
