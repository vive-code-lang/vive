#include <cstdint>
#include <map>
#include <set>

using Word = std::uint64_t;
extern "C" void tree_start(), tree_stop();

static Word source_key(Word n, Word i, Word shape) {
    switch (shape) {
        case 0: return 2*i+1;
        case 1: return 2*i;
        case 2: return 2*(n+i);
        default: return 4*i;
    }
}

// Merge into source so that equivalent keys retain the source's node.
// Only the displaced destination nodes remain for clear to settle.
template<class Tree>
static void append(Tree &tree, Tree &source) {
    if (source.empty()) return;
    source.merge(tree);
    tree.clear();
    tree.swap(source);
}

static void fold(Word &h, Word x) { h=h*33+x; }

extern "C" bool vive_measure_map(Word n, Word m, Word shape, Word *out) {
    std::map<Word,Word> tree, source;
    for (Word i=0; i<n; ++i) tree.emplace(2*i,2*i+2000000);
    for (Word i=0; i<m; ++i) {
        Word k=source_key(n,i,shape);
        source.emplace(k,k+3000000);
    }
    tree_start();
    append(tree,source);
    tree_stop();
    Word h=7;
    for (auto [k,v] : tree) { fold(h,k); fold(h,v); }
    fold(h,0xfeed);
    for (auto [k,v] : source) { fold(h,k); fold(h,v); }
    *out=h;
    return true;
}
extern "C" bool vive_measure_set(Word n, Word m, Word shape, Word *out) {
    std::set<Word> tree, source;
    for (Word i=0; i<n; ++i) tree.insert(2*i);
    for (Word i=0; i<m; ++i) source.insert(source_key(n,i,shape));
    tree_start();
    append(tree,source);
    tree_stop();
    Word h=7;
    for (Word k : tree) fold(h,k);
    fold(h,0xfeed);
    for (Word k : source) fold(h,k);
    *out=h;
    return true;
}
