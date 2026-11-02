#include <algorithm>
#include <cstdint>
#include <vector>
using Byte=std::uint8_t;
using Word=std::uint64_t;
extern "C" bool cpp_std_primitive_octets_seek(const Byte *raw,std::size_t n,Word start,Word skip,Word count,
                                             Word target,Word reverse,Word *result) {
    if (target>255) return false;
    std::vector<Byte> owner(raw,raw+n);
    if (start>n || skip>n-start || count>n-start-skip) return false;
    auto begin=owner.begin()+start+skip, end=begin+count;
    if (reverse) {
        auto last=std::find(std::make_reverse_iterator(end),std::make_reverse_iterator(begin),target);
        if (last.base()==begin) return false;
        *result=last.base()-begin-1;
    } else {
        auto first=std::find(begin,end,target);
        if (first==end) return false;
        *result=first-begin;
    }
    return true;
}
