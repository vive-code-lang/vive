#include <algorithm>
#include <cstdint>
#include <deque>
#include <memory>

using Word=std::uint64_t;
#ifdef OWNED
struct Item { Word id; std::unique_ptr<Word[]> data; Word length; };
static_assert(sizeof(Item)==24);
static Item make(Word id,Word tag) { return {id,std::unique_ptr<Word[]>(new Word[2]{tag,tag^90}),2}; }
static Word tag(const Item& x) { return x.data[0]; }
static Word identity(const Item& x) { return x.id; }
static void revise(Item& x,Word mode) {
    Word t=tag(x)^1;
    if(mode==2) x=make(x.id,t);
    else { x.data[0]=t; x.data[1]=t^90; }
}
#else
using Item=Word;
static Item make(Word id,Word tag) { return id*8+tag; }
static Word tag(Item x) { return x&7; }
static Word identity(Item x) { return x>>3; }
static void revise(Item& x,Word) { x^=1; }
#endif
static bool keep(Word tag,Word predicate) {
    switch(predicate) { case 0:return true; case 1:return false; case 2:return (tag&1)==0; default:return tag!=1; }
}
extern "C" __attribute__((noinline)) void xatu_filter(std::deque<Item>& q,Word limit,Word predicate,Word mode,Word& h) {
    Word seen=0;
    if(mode==0) {
        std::erase_if(q,[&](const Item& x) {
            if(seen==limit) return false;
            ++seen;h=h*33+tag(x);
            return !keep(tag(x),predicate);
        });
    } else {
        auto dst=q.begin();
        for(auto src=q.begin();src!=q.end();++src) {
            if(seen<limit) {
                ++seen;h=h*33+tag(*src);
                revise(*src,mode);
                if(!keep(tag(*src),predicate)) continue;
            }
            if(src!=dst) *dst=std::move(*src);
            ++dst;
        }
        q.erase(dst,q.end());
    }
    h=h*33+seen;
}
extern "C" __attribute__((noinline)) bool vive_retained(Word,Word n,Word front,Word limit,Word pred,Word mode,Word* result) {
    std::deque<Item> q;
    for(Word i=0;i<n;++i) {
        auto item=make(i,i&3);
        if(i<front) q.push_front(std::move(item)); else q.push_back(std::move(item));
    }
    Word h=11;
    xatu_filter(q,limit,pred,mode,h);
    h=h*33+q.size();
    while(!q.empty()) {
        const Item& x=q.front();h=(h*33+identity(x))*33+tag(x);q.pop_front();
    }
    *result=h;return true;
}
