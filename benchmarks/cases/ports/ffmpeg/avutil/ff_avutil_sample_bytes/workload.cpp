#include "bench.hpp"
#include <cstring>
#include <vector>
namespace {
using W=std::uint64_t;
using Byte=std::uint8_t;
using Call=bool(*)(const Byte*,W,Byte*,W,W,W,W,W,W,W*);
struct Shape {std::string_view name;W op,a,b,c,value,length;};
constexpr Shape shapes[]={{"packed-copy",0,0,0,0,0,388},{"overlap-right",1,4,12,204,0,388},
                           {"overlap-left",1,12,4,204,0,388},{"u8-silence",2,2,128,97,128,256},
                           {"s32p-silence",2,10,320,284,0,3200}};
}
bench::Sample bench::exercise(void *symbol,const Settings &s) {
    auto call=reinterpret_cast<Call>(symbol);
    for(auto x:shapes) {
        if(x.name!=s.shape)continue;
        std::vector<Byte> source(x.length),target(x.length+1);
        for(W i=0;i<x.length;++i){source[i]=Byte(i*27+s.seed);target[i]=Byte(9+i);}
        target.back()=165;auto gold=target;W expected=0;
        if(x.op==0){std::copy(source.begin(),source.end(),gold.begin());expected=source.size();}
        if(x.op==1){auto prior=gold;std::copy_n(prior.begin()+x.a,x.c,gold.begin()+x.b);expected=x.c;}
        if(x.op==2){for(W p=0;p<x.a;++p)std::fill_n(gold.begin()+p*x.b,x.c,Byte(x.value));expected=x.a*x.c;}
        W wrote=UINT64_MAX;
        require(call(source.data(),source.size(),target.data(),x.length,x.op,x.a,x.b,x.c,x.value,&wrote)
                && target==gold && wrote==expected,"sample bytes, padding or extent differ");
        auto snapshot=target;wrote=UINT64_MAX;
        require(!call(source.data(),source.size(),target.data(),0,x.op,x.a,x.b,x.c,x.value,&wrote)
                && wrote==UINT64_MAX && target==snapshot,"refused sample write changed bytes");
        return measure(s,[&](W i) {
            W out=0;require(call(source.data(),source.size(),target.data(),x.length,x.op,x.a,x.b,x.c,x.value,&out),"sample write refused");
            return out*257+target[i%x.length];
        });
    }
    throw std::invalid_argument("unknown sample operation");
}
