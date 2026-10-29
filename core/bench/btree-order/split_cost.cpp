#include <cstdint>
#include <map>
#include <set>
#include <utility>

using Word = std::uint64_t;
extern "C" void tree_start(), tree_stop();

static Word rank(Word n, Word shape, Word i) {
    const Word pos = shape == 0 ? i : shape == 1 ? n - 1 - i : (31*i + 17) % n;
    return 2*pos + 1;
}

// Move node handles from the shorter partition. Both containers keep their order.
template<class Tree>
static Tree split(Tree &low, Word q) {
    Tree high;
    const auto boundary = low.lower_bound(q);
    if (boundary == low.begin()) {
        high.swap(low);
        return high;
    }
    if (boundary == low.end()) return high;
    auto left = boundary;
    auto right = boundary;
    while (left != low.begin() && right != low.end()) {
        --left;
        ++right;
    }
    const bool move_low = left == low.begin();
    auto it = move_low ? low.begin() : boundary;
    const auto stop = move_low ? boundary : low.end();
    while (it != stop) {
        auto current = it++;
        high.insert(high.end(), low.extract(current));
    }
    if (move_low) high.swap(low);
    return high;
}

static void fold(Word &h, Word v) { h = h*33 + v; }
extern "C" bool vive_measure_map(Word n, Word q, Word shape, Word *out) {
    std::map<Word,Word> low;
    for (Word i=0; i<n; ++i) {
        Word k=rank(n,shape,i);
        low.emplace(k,k+2000000);
    }
    tree_start();
    auto high=split(low,q);
    tree_stop();
    Word h=7;
    for (const auto &[k,v] : low) { fold(h,k); fold(h,v); }
    fold(h,0xfeed);
    for (const auto &[k,v] : high) { fold(h,k); fold(h,v); }
    *out=h;
    return true;
}
extern "C" bool vive_measure_set(Word n, Word q, Word shape, Word *out) {
    std::set<Word> low;
    for (Word i=0; i<n; ++i) low.insert(rank(n,shape,i));
    tree_start();
    auto high=split(low,q);
    tree_stop();
    Word h=7;
    for (Word k : low) fold(h,k);
    fold(h,0xfeed);
    for (Word k : high) fold(h,k);
    *out=h;
    return true;
}
