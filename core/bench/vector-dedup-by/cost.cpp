#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <memory>
#include <span>
#include <vector>

#ifdef OWNED
struct Item {
    std::unique_ptr<std::uint64_t[]> data;
    std::size_t size;
    friend bool operator==(const Item& a,const Item& b) {
        return std::ranges::equal(std::span(a.data.get(),a.size),std::span(b.data.get(),b.size));
    }
};
static_assert(sizeof(Item)==16 && alignof(Item)==8);
static Item make(std::uint64_t tag) {
    return {std::unique_ptr<std::uint64_t[]>(new std::uint64_t[2]{tag,tag^90}),2};
}
static std::uint64_t tag(const Item& x) { return x.data[0]; }
#else
using Item=std::uint64_t;
static_assert(sizeof(Item)==8 && alignof(Item)==8);
static Item make(std::uint64_t tag) { return tag; }
static std::uint64_t tag(const Item& x) { return x; }
#endif

#ifdef MARKERS
extern "C" __attribute__((noinline))
#else
static __attribute__((always_inline)) inline
#endif
std::uint64_t xatu_dedup_region(std::vector<Item>& vec,std::uint64_t method) {
    std::uint64_t calls=0;
    auto end=std::unique(vec.begin(),vec.end(),[&](const Item& earlier,const Item& later) {
        if (method==0) { ++calls; return earlier==later; }
        calls+=2;
        return static_cast<std::uint8_t>(tag(earlier))==static_cast<std::uint8_t>(tag(later));
    });
    vec.erase(end,vec.end());
    return calls;
}

extern "C" __attribute__((noinline))
bool clang_dedup_work(std::uint64_t n,std::uint64_t shape,std::uint64_t method,
                      std::uint64_t spare,std::uint64_t* result) {
    std::vector<Item> vec;
    vec.reserve(n+spare);
    for (std::uint64_t i=0;i<n;++i) {
        std::uint64_t x=shape==0?i:shape==1?0:shape==2?i/4:shape==3?i&1:i*256;
        vec.push_back(make(x));
    }
#ifdef CHECK_ADDRESSES
    auto backing=vec.data();
    auto cap=vec.capacity();
    std::vector<std::uint64_t> expected;
#ifdef OWNED
    std::vector<const std::uint64_t*> original;
#endif
    for (const auto& x:vec) {
        if (!expected.empty() && (method==0?expected.back()==tag(x):
            static_cast<std::uint8_t>(expected.back())==static_cast<std::uint8_t>(tag(x)))) continue;
        expected.push_back(tag(x));
#ifdef OWNED
        original.push_back(x.data.get());
#endif
    }
#endif
    auto h=xatu_dedup_region(vec,method)+231;
#ifdef CHECK_ADDRESSES
    assert(backing==vec.data() && cap==vec.capacity() && expected.size()==vec.size());
    for (std::size_t i=0;i<vec.size();++i) {
        assert(tag(vec[i])==expected[i]);
#ifdef OWNED
        assert(original[i]==vec[i].data.get() && vec[i].size==2 && vec[i].data[1]==(expected[i]^90));
#endif
    }
#endif
    while (!vec.empty()) {
        h=h*33+tag(vec.back());
        vec.pop_back();
    }
    *result=h;
    return true;
}

#ifdef IDENTIFY_LIBRARY
int main() {
    std::printf("Clang %d.%d.%d libstdc++ %d %d element %zu/%zu\n",__clang_major__,__clang_minor__,
                __clang_patchlevel__,_GLIBCXX_RELEASE,__GLIBCXX__,sizeof(Item),alignof(Item));
}
#endif
