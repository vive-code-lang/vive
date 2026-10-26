#include <cstdint>
#include <deque>
#include <list>
#include <utility>
#include <vector>

using Word = std::uint64_t;
using Pair = std::vector<Word>;

static Word read(Word h, const Pair& value) { return (h*33+value[0])*33+value[1]; }

template<class Container>
static Word prepare(Container& c, Word n) {
    for (Word i=0; i<n; ++i) c.push_back(Pair{i,i^90});
    for (Word i=0; i<n/4; ++i) {
        auto x=std::move(c.front());
        c.pop_front();
        c.push_back(std::move(x));
    }
    Word h=c.size();
    return c.empty() ? h : read(read(h,c.front()),c.back());
}

extern "C" bool run_deque_reads(Word n, Word mode, Word *out) {
    std::deque<Pair> q;
    Word h=prepare(q,n);
    for (Word i=0; i<n; ++i) {
        Word index=mode==0 ? i : (i*2654435761+109)&(n-1);
        h=read(h,q[index]);
    }
    *out=h;
    return true;
}

extern "C" bool run_list_reads(Word n, Word mode, Word *out) {
    std::list<Pair> list;
    Word h=prepare(list,n);
    if (mode==0) {
        for (auto& x : list) h=read(h,x);
    } else {
        for (auto it=list.rbegin(); it!=list.rend(); ++it) h=read(h,*it);
    }
    *out=h;
    return true;
}
