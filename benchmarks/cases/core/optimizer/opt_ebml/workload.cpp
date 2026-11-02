#include "opt_driver.hpp"
namespace bench {
using opt::Word;
static Word bits(Word x) {
    if (!x) return 0;
    unsigned exponent=0; for (Word v=x; v>1; v>>=1) ++exponent;
    Word significant;
    if (exponent<=52) significant=x<<(52-exponent);
    else {
        auto shift=exponent-52;Word half=Word(1)<<(shift-1);
        significant=x>>shift;
        Word remainder=x&((half<<1)-1);
        if (remainder>half || (remainder==half && (significant&1))) ++significant;
        if (significant==(Word(1)<<53)) {significant>>=1;++exponent;}
    }
    return (Word(exponent+1023)<<52) | (significant & ((Word(1)<<52)-1));
}
Sample exercise(void *symbol,const Settings &settings) {
    auto fn=reinterpret_cast<bool (*)(Word,Word*)>(symbol);
    auto corpus=opt::words(128,settings.seed);
    for (unsigned i=0;i<128;++i) {
        if (settings.shape=="ties") {
            unsigned shift=1+i%11;
            corpus[i]=((Word(1)<<52) | (corpus[i] & ((Word(1)<<52)-1)))<<shift;
            corpus[i]+=Word(1)<<(shift-1);
        } else if(i%4==0) corpus[i]&=255;
    }
    corpus[0]=0;corpus[1]=UINT64_MAX;
    for (Word value:corpus) {Word out;require(fn(value,&out) && out==bits(value),"incorrect rounded binary64");}
    return measure(settings,[&](Word i){Word out;require(fn(corpus[i%128],&out),"conversion refused");return out;});
}
}
