#include <algorithm>
#include <array>
#include <cstdint>
#include <memory>
#include <vector>
extern "C" bool clone_clock_start(uint64_t);
extern "C" bool clone_clock_stop(uint64_t);

template<bool Reuse> struct Item {
    std::unique_ptr<std::array<uint64_t,2>> data;
    explicit Item(uint64_t x):data(std::make_unique<std::array<uint64_t,2>>(std::array<uint64_t,2>{x,x^90})) {}
    Item(Item&&)=default;
    Item& operator=(Item&&)=default;
    Item& operator=(const Item& other) {
        if constexpr(Reuse) *data=*other.data;
        else data=std::make_unique<std::array<uint64_t,2>>(*other.data);
        return *this;
    }
};
template<class T,class Value> static uint64_t measure(uint64_t n,uint64_t lo,uint64_t hi,uint64_t mode,Value value) {
    std::vector<T> dst,src; dst.reserve(n);src.reserve(hi-lo);
    for(uint64_t i=0;i<n;++i) dst.emplace_back(2000+i);
    for(uint64_t i=0;i<hi-lo;++i) src.emplace_back(1000+i);
    clone_clock_start(mode);
    std::copy(src.begin(),src.end(),dst.begin()+lo);
    clone_clock_stop(mode);
    uint64_t digest=17;
    for(auto const& x:dst) digest=digest*131+value(x);
    for(auto const& x:src) digest=digest*131+value(x);
    return digest;
}
extern "C" uint64_t stock_clone(uint64_t n,uint64_t lo,uint64_t hi,uint64_t mode) {
    if(!mode)return measure<uint64_t>(n,lo,hi,mode,[](uint64_t x){return x;});
    if(mode==1)return measure<Item<true>>(n,lo,hi,mode,[](auto const& x){return (*x.data)[0];});
    return measure<Item<false>>(n,lo,hi,mode,[](auto const& x){return (*x.data)[0];});
}
