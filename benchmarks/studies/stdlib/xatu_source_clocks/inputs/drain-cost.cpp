extern "C" {
void xatu_drain_clock_start(void);
void xatu_drain_clock_stop(void);
}
#include <cstdint>
#include <deque>
#include <memory>

using Word=std::uint64_t;
#ifdef OWNED
struct Item { Word id; std::unique_ptr<Word[]> data; Word length; };
static_assert(sizeof(Item)==24);
static Item make(Word id) {Word tag=id&3;return {id,std::unique_ptr<Word[]>(new Word[2]{tag,tag^90}),2};}
static Word fold(Word h,const Item& x){return (33*h+x.id)*33+x.data[0];}
#else
using Item=Word;
static Item make(Word id){return (id<<3)+(id&3);}
static Word fold(Word h,Item x){return (33*h+(x>>3))*33+(x&7);}
#endif
extern "C" __attribute__((noinline)) void xatu_drain(std::deque<Item>& q,Word lo,Word hi,Word style,Word limit,Word& h){
    if(lo>hi || hi>q.size()){h=13;return;}
    Word a=lo,b=hi;
    h=11;
    for(Word seen=0;seen<limit;++seen){
        h=33*h+(b-a);
        if(a==b)break;
        bool back=style==1 || (style==2 && (seen&1));
        h=fold(h,q[back?--b:a++]);
    }
    h=33*h+(a==b?7:9);
    q.erase(q.begin()+lo,q.begin()+hi);
}
extern "C" __attribute__((noinline)) bool vive_drain(Word,Word n,Word front,Word lo,Word hi,Word style,Word limit,Word* out){
    std::deque<Item> q;
    for(Word i=0;i<n;++i){
        if(i<front)q.push_front(make(i));else q.push_back(make(i));
    }
    Word h=0;xatu_drain_clock_start(); xatu_drain(q,lo,hi,style,limit,h); xatu_drain_clock_stop();h=33*h+q.size();
    while(!q.empty()){h=fold(h,q.front());q.pop_front();}
    *out=h;return true;
}
