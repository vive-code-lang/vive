#include <cstdint>
#include <map>

using Word = std::uint64_t;
extern "C" void tree_start(), tree_stop();

static bool measure(Word n, Word limit, Word mode, bool mixed, Word *out) {
    std::map<Word,Word> tree;
    for (Word i=0;i<n;++i) {
        Word key=2*(i%2 ? n-1-i/2 : i/2);
        tree.emplace(key,key+11);
    }
    Word h=7;
    tree_start();
    auto first=mode==2 ? tree.lower_bound(n/2) : tree.begin();
    auto last=mode==2 ? tree.lower_bound(n+n/2) : tree.end();
    for (Word i=0;i<limit && first!=last;++i) {
        auto at=mixed && i%2 ? --last : first++;
        at->second+=i+7;
        h=h*33+at->second;
    }
    tree_stop();
    for (auto [key,value]:tree) h=(h*33+key)*33+value;
    *out=h;
    return true;
}

extern "C" bool vive_measure_forward(Word n, Word limit, Word mode, Word *out) {
    return measure(n,limit,mode,false,out);
}
extern "C" bool vive_measure_mixed(Word n, Word limit, Word mode, Word *out) {
    return measure(n,limit,mode,true,out);
}
