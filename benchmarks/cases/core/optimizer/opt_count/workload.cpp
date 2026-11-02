#include "opt_driver.hpp"
namespace bench {
using opt::Word;
Sample exercise(void *symbol,const Settings &s) {
    auto fn=reinterpret_cast<bool (*)(Word,Word *,Word *)>(symbol);
    auto corpus=opt::words(128,s.seed);
    corpus[0]=0;
    for (unsigned b=0;b<64;++b) corpus[b+1]=Word(1)<<b;
    for (Word x:corpus) {
        Word high=64,low=64;
        for (unsigned b=0;b<64;++b) if (x & (Word(1)<<b)) { low=std::min(low,Word(b)); high=std::min(high,Word(63-b)); }
        Word h,l;
        require(fn(x,&h,&l) && h==high && l==low,"zero count");
    }
    Word out=99;
    require(!fn(3,&out,&out) && out==99,"overlapping counts");
    return measure(s,[&](Word i){Word h,l;require(fn(corpus[i%128],&h,&l),"word refused");return h*65+l;});
}
}
