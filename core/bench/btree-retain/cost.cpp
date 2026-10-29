#include <cstdint>
#include <map>
#include <set>

using word = std::uint64_t;
extern "C" void tree_start(), tree_stop();
static word key(word n, word shape, word i) {
    if (!shape) return i+1;
    if (shape==1) return n-i;
    return i%2 ? n-i/2 : i/2+1;
}
static void fold(word &h, word item) { h = h*33 ^ item; }

extern "C" __attribute__((noinline)) void map_work(std::map<word,word> &tree, word mask, word &visits, word &h) {
    for (auto it=tree.begin(); it!=tree.end();) {
        auto &[rank,value]=*it;
        value += 256 + visits;
        ++visits;
        if ((mask >> (rank&7)) & 1) ++it;
        else { fold(h,rank); fold(h,value); it=tree.erase(it); }
    }
}
extern "C" __attribute__((noinline)) void set_work(std::set<word> &tree, word mask, word &visits, word &h) {
    for (auto it=tree.begin(); it!=tree.end();) {
        ++visits;
        if ((mask >> (*it&7)) & 1) ++it;
        else { fold(h,*it); it=tree.erase(it); }
    }
}
extern "C" bool vive_measure_map(word n, word mask, word shape, word *h) {
    std::map<word,word> tree;
    for (word i=0;i<n;++i) { word rank=key(n,shape,i); tree.emplace(rank,3*rank); }
    word visits=0; *h=0;
    tree_start(); map_work(tree,mask,visits,*h); tree_stop();
    *h ^= visits;
    while (!tree.empty()) {
        auto it=tree.begin(); fold(*h,it->first); fold(*h,it->second); tree.erase(it);
    }
    return true;
}
extern "C" bool vive_measure_set(word n, word mask, word shape, word *h) {
    std::set<word> tree;
    for (word i=0;i<n;++i) tree.insert(key(n,shape,i));
    word visits=0; *h=0;
    tree_start(); set_work(tree,mask,visits,*h); tree_stop();
    *h ^= visits;
    while (!tree.empty()) { auto it=tree.begin(); fold(*h,*it); tree.erase(it); }
    return true;
}
