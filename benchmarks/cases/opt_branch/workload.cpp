#include "opt_driver.hpp"
namespace bench {
using opt::Word;
Sample exercise(void *symbol,const Settings &s) {
    auto fn=reinterpret_cast<bool (*)(Word,Word,Word,Word*)>(symbol);
    auto corpus=opt::words(129,s.seed);
    for (unsigned i=0;i<128;++i) {
        Word expected=corpus[i]^7;
        if (i%5==0 || corpus[i]>=corpus[i+1]) expected^=Word(1)<<63;
        Word out;require(fn(corpus[i],corpus[i+1],i%5==0,&out) && out==expected,"joined branch");
    }
    return measure(s,[&](Word j){auto i=j%128;Word out;require(fn(corpus[i],corpus[i+1],i%5==0,&out),"branch refused");return out;});
}
}
