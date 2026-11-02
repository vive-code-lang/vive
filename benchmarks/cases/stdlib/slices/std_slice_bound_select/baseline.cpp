#include "mutation.hpp"
#include <numeric>
static Word input(Word i, Word n, Word shape) {
    switch (shape) {
    case 0: return i;
    case 1: return n-i;
    case 2: return (i*11939+17)%97;
    case 3: {
        Word x=(i^(i>>30))*UINT64_C(13787848793156543929);
        x=(x^(x>>27))*UINT64_C(10723151780598845931);
        return x^(x>>31);
    }
    case 4: return std::min(i,n-i);
    default: return 17;
    }
}
extern "C" bool vive_bound_select(Word n, Word cut, Word shape, Word rank, Word *result) {
    if (n == UINT64_MAX) return slice_clock_elapsed(cut,result);
    std::vector<Word> values;
    values.reserve(n);
    for (Word i=0; i<n; ++i) values.push_back(input(i,n,shape));
    rotation_meter(1);
    auto child=std::span(values).subspan(cut);
    std::nth_element(child.begin(),child.begin()+rank,child.end());
    rotation_meter(0);
    auto low=child.first(rank), high=child.subspan(rank+1);
    Word h=drain(std::span(values).first(cut),7);
    for (Word part : {std::accumulate(low.begin(),low.end(),Word{0}),
                      std::accumulate(low.begin(),low.end(),Word{0},std::bit_xor<Word>()),child[rank],
                      std::accumulate(high.begin(),high.end(),Word{0}),
                      std::accumulate(high.begin(),high.end(),Word{0},std::bit_xor<Word>())}) h=h*33+part;
    *result=h;
    return true;
}
