#define MARKERS
#include "cost.cpp"
#include "observe.h"

extern "C" void compare_one(size_t n,unsigned shape,unsigned method) {
    std::vector<Item> vec;
    vec.reserve(n);
    for(size_t i=0;i<n;++i)vec.push_back(make(shape==0?i:i/4));
    auto *backing=vec.data();
    clock_begin();
    auto calls=xatu_dedup_region(vec,method);
    clock_end();
    assert(backing==vec.data());
    verify_words(vec.data(),vec.size(),calls);
}
extern "C" uint64_t stock_entry(size_t n,unsigned shape,unsigned method) {
    uint64_t h=0;
    assert(clang_dedup_work(n,shape,method,0,&h));
    return h;
}
