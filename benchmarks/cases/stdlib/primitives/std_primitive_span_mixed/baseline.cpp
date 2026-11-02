// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "span_admission.hpp"
using namespace span_abi;

extern "C" bool cpp_std_primitive_span_mixed(const Word *a,std::size_t n,const Word *b,std::size_t m,
    const std::uint8_t *src,std::size_t s,std::uint8_t *dst,std::size_t d,Word mode,Word *first,Word *length) {
    Range left, right;
    if (!word_range(a,n,left) || !word_range(b,m,right) ||
        !admits(std::array{left,right,Range{src,s}},
                std::array{Range{dst,d},Range{first,8},Range{length,8}})) return false;
    if (!n || !m || !s || !d) return false;
    *dst=*src;
    if (mode==1 || mode==2) return false;
    *first=*a+*b; *length=n;
    return true;
}
