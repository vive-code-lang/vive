#include <algorithm>
#include <cstdint>
#include <deque>
#include <memory>

using Word=std::uint64_t;
#ifdef OWNED
struct Item {
    std::unique_ptr<Word[]> data;
    std::size_t size;
    explicit Item(Word key):data(new Word[2]{key,key^90}),size(2){}
};
static Word key(const Item& v){return v.data[0];}
#else
using Item=Word;
static Word key(const Item& v){return v;}
#endif

extern "C" __attribute__((noinline)) Word deque_queries(const std::deque<Item>& ring,Word n,Word rounds,Word mode){
    Word total=0,mask=2*n-1;
    for(Word i=0;i<rounds;++i){
        Word needle=(i*2654435761u+17)&mask;
        auto projection=[mode](const Item& v){auto k=key(v);return mode==1?(k>>1)*3:k;};
        auto before=[&](const Item& v){return projection(v)<needle;};
        auto p=mode==2?std::partition_point(ring.begin(),ring.end(),before):
                       std::lower_bound(ring.begin(),ring.end(),needle,
                                        [&](const Item& v,Word q){return projection(v)<q;});
        bool found=mode!=2&&p!=ring.end()&&projection(*p)==needle;
        total=total*257+2*static_cast<Word>(p-ring.begin())+found;
    }
    return total;
}
extern "C" bool vive_searching(Word n,Word pivot,Word rounds,Word mode,Word *result){
    std::deque<Item> ring;
    for(Word id=pivot;id>0;--id)ring.emplace_front(2*(id-1));
    for(Word id=pivot;id<n;++id)ring.emplace_back(2*id);
    *result=deque_queries(ring,n,rounds,mode);
    return true;
}
