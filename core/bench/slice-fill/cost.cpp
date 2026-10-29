#include <algorithm>
#include <cstdint>
#include <memory>
#include <vector>
using Word=std::uint64_t;

#ifdef WORDS
extern "C" __attribute__((noinline)) bool xatu_fill_words(std::vector<Word>& v,Word lo,Word hi,Word value) {
    if(lo>hi || hi>v.size())return false;
    std::fill(v.begin()+lo,v.begin()+hi,value);return true;
}
extern "C" __attribute__((noinline)) bool vive_fill(Word n,Word lo,Word hi,Word value,Word* out) {
    std::vector<Word> v;v.reserve(n);
    for(Word i=0;i<n;++i)v.push_back(i&3);
    Word h=xatu_fill_words(v,lo,hi,value)?11:13;
    while(!v.empty()){h=33*h+v.back();v.pop_back();}
    *out=h;return true;
}
#else
struct Item {
    std::unique_ptr<Word[]> words;
    Word len;
    explicit Item(Word t):words(new Word[2]{t,t^90}),len(2){}
    Item(Item&&)=default;
    Item& operator=(Item&&)=default;
    Item& operator=(const Item& source) {
#ifdef REPLACING
        *this=Item(source.words[0]);
#else
        std::copy_n(source.words.get(),2,words.get());
#endif
        return *this;
    }
};
static_assert(sizeof(Item)==16);
extern "C" __attribute__((noinline)) Word xatu_fill_with(std::vector<Item>& v,Word lo,Word hi,Word& count) {
    if(lo>hi || hi>v.size())return 13;
    std::generate(v.begin()+lo,v.begin()+hi,[&] {return Item(32+count++);});
    return 11;
}
extern "C" __attribute__((noinline)) Word xatu_fill_clone(std::vector<Item>& v,Word lo,Word hi,Word& count) {
    Item seed(19);
    if(lo>hi || hi>v.size())return 13;
    if(lo<hi) {
        std::fill(v.begin()+lo,v.begin()+hi-1,seed);
        v[hi-1]=std::move(seed);count=hi-lo-1;
    }
    return 11;
}
extern "C" __attribute__((noinline)) bool vive_fill(Word n,Word lo,Word hi,Word mode,Word,Word* out) {
    std::vector<Item> v;v.reserve(n);
    for(Word i=0;i<n;++i)v.emplace_back(i&3);
    Word count=0;
    Word edge=mode?xatu_fill_clone(v,lo,hi,count):xatu_fill_with(v,lo,hi,count);
    Word h=edge*33+count;
    while(!v.empty()){h=33*h+v.back().words[0];v.pop_back();}
    *out=h;return true;
}
#endif
