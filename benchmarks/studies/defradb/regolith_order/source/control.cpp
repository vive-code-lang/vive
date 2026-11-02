#include <algorithm>
#include <compare>
#include <cstddef>
#include <cstdint>
extern "C" uint64_t order(const uint8_t *a,size_t n,const uint8_t *b,size_t m) {
    auto cmp=std::lexicographical_compare_three_way(a,a+n,b,b+m);
    return cmp<0?0:cmp>0?2:1;
}
