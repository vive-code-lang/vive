#include "mutation.hpp"
static Word value(Word i, Word n, Word shape) {
    if (shape == 0) return i;
    if (shape == 1) return n-i;
    if (shape == 2) return (i*11939+17)%97;
    if (shape == 3) {
        Word x = (i^(i>>30))*UINT64_C(13787848793156543929);
        x = (x^(x>>27))*UINT64_C(10723151780598845931);
        return x^(x>>31);
    }
    return (i%32 == 0 && i+1<n) ? i+1 : (i%32 == 1 ? i-1 : i);
}
extern "C" bool vive_bound_sort(Word n, Word cut, Word which, Word shape, Word *result) {
    if (n == UINT64_MAX) return slice_clock_elapsed(cut,result);
    std::vector<Word> data;
    data.reserve(n);
    for (Word i=0; i<n; ++i) data.push_back(value(i,n,shape));
    rotation_meter(1);
    auto child = which ? std::span(data).subspan(cut) : std::span(data).first(cut);
#if DESCENDING
    std::sort(child.begin(),child.end(),std::greater<Word>());
#else
    std::sort(child.begin(),child.end());
#endif
    rotation_meter(0);
    *result = drain(data,7);
    return true;
}
