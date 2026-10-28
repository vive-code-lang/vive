#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <limits>
#include <vector>

using Word = std::uint64_t;
using Words = std::vector<Word>;
struct Owner {
    std::unique_ptr<Word[]> data;
    std::size_t size;
    explicit Owner(Word tag) : data(new Word[2]{tag, tag^90}), size(2) {}
    Owner(const Owner& old) : data(new Word[old.size]), size(old.size) {
        std::copy_n(old.data.get(), size, data.get());
    }
    Owner(Owner&&) noexcept = default;
    Owner& operator=(Owner&&) noexcept = default;
};
static_assert(sizeof(Owner)==16 && alignof(Owner)==8);
using Owners = std::vector<Owner>;

extern "C" __attribute__((noinline)) bool vive_repeat_region(
        const Words& src, Word first, Word stop, Word copies, Words& dest) {
    const auto width=stop-first;
    if (width && copies > std::numeric_limits<Word>::max()/width) return false;
    dest.reserve(width*copies);
    if (width==0) return true;
    for (Word i=0; i<copies; ++i)
        dest.insert(dest.end(), src.begin()+first, src.begin()+stop);
    return true;
}
extern "C" __attribute__((noinline)) void vive_clone_region(
        const Owners& src, Word first, Word stop, Word limit, Owners& dest) {
    const auto count=std::min(stop-first, limit);
    for (Word i=0; i<count; ++i) dest.push_back(src[first+i]);
}

#ifdef WORDS
extern "C" bool vive_clone_cost(Word n, Word first, Word stop, Word copies, Word one, Word *result) {
    Words src, dest;
    src.reserve(n);
    for (Word i=0; i<n; ++i) src.push_back(i+7);
    if (first>stop || stop>n) return false;
    if (!vive_repeat_region(src,first,stop,one ? 1 : copies,dest)) return false;
    Words{}.swap(src);
    Word h=dest.size();
    for (auto i=dest.rbegin(); i!=dest.rend(); ++i) h=h*33+*i;
    *result=h;
    return true;
}
#else
extern "C" bool vive_clone_cost(Word n, Word first, Word stop, Word extend, Word prefix,
                                 Word limit, Word retry, Word report, Word *result) {
    Owners src, dest;
    src.reserve(n);
    for (Word i=0; i<n; ++i) src.emplace_back(i);
    if (first>stop || stop>n || retry) return false;
    if (extend) {
        dest.reserve(prefix);
        for (Word i=0; i<prefix; ++i) dest.emplace_back(64+i);
    }
    dest.reserve(dest.size()+stop-first);
    vive_clone_region(src,first,stop,limit,dest);
    while (!src.empty()) src.pop_back();
    Owners{}.swap(src);
    const auto length=dest.size();
    Word h=length;
    while (!dest.empty()) {
        h=h*33+dest.back().data[0];
        dest.pop_back();
    }
    *result=report==0 ? h : report==1 ? length : std::min(stop-first,limit);
    return true;
}
#endif
