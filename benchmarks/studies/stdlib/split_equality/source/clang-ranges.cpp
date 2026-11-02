#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <memory>
#include <ranges>
#include <span>
#include <vector>

#ifdef OWNED
struct Element {
    std::unique_ptr<std::uint64_t[]> data;
    std::size_t length;
    friend bool operator==(const Element& a,const Element& b) {
        return std::ranges::equal(std::span(a.data.get(),a.length),std::span(b.data.get(),b.length));
    }
};
static_assert(sizeof(Element)==16 && alignof(Element)==8);
static Element make(std::uint64_t tag) {
    return {std::unique_ptr<std::uint64_t[]>(new std::uint64_t[2]{tag,tag^90}),2};
}
#else
using Element=std::uint64_t;
static_assert(sizeof(Element)==8 && alignof(Element)==8);
static Element make(std::uint64_t tag) { return tag; }
#endif

using Fixture=std::vector<Element>;
extern "C" Fixture* state_make(std::uint64_t n,std::uint64_t) {
    auto f=std::make_unique<Fixture>();
    f->reserve(n);
    for (std::uint64_t i=0;i<n;++i) {
#ifdef REPEATED
        f->push_back(make((i&3)+7));
#else
        f->push_back(make(i*33+7));
#endif
    }
    return f.release();
}

extern "C" __attribute__((noinline))
bool state_query(const Fixture* fixture,std::uint64_t mode,std::uint64_t* result) {
    if (mode!=2) return false;
    std::span<const Element> data(*fixture);
    // The Vive/Rust operation yields one empty chunk on empty input.
    if (data.empty()) {
        *result=7*33*33;
        return true;
    }
    auto needle=data.first(1);
    std::uint64_t h=7;
#ifdef CHECK_SLICES
    std::size_t first=0;
#endif
    for (auto chunk : std::views::split(data,needle)) {
        auto length=static_cast<std::uint64_t>(std::ranges::distance(chunk));
#ifdef CHECK_SLICES
        std::size_t end=first;
        while (end<data.size() && !(data[end]==needle.front())) ++end;
        assert(std::to_address(chunk.begin())==data.data()+first);
        assert(std::to_address(chunk.end())==data.data()+end && length==end-first);
        first=end+1;
#endif
        h=h*33+length;
    }
#ifdef CHECK_SLICES
    assert(first==data.size()+1);
#endif
    *result=h*33+data.size();
    return true;
}

extern "C" void state_drop(Fixture* f) { delete f; }

#ifdef IDENTIFY_LIBRARY
int main() {
    std::printf("Clang %d.%d.%d libstdc++ %d %d element %zu/%zu\n",__clang_major__,__clang_minor__,
                __clang_patchlevel__,_GLIBCXX_RELEASE,__GLIBCXX__,sizeof(Element),alignof(Element));
}
#endif
