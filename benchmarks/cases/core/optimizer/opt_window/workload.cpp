#include "opt_driver.hpp"
namespace bench {
using opt::Word;
Sample exercise(void *symbol,const Settings &s) {
    auto fn=reinterpret_cast<bool (*)(Word,Word,Word,Word*)>(symbol);
    for (Word side:{0,1}) for (Word last:{0,127,255}) {
        Word out,expected=9+last;
        for (Word step=128;step;step/=2) expected+=9+(side ? step : 256-step);
        require(fn(256,side,last,&out) && out==expected,"span window endpoint");
    }
    Word refused=91;
    require(!fn(256,0,256,&refused) && refused==91,"unrelated final load must refuse");
    return measure(s,[&](Word i){Word out;require(fn(256,i&1,(s.seed+i)%256,&out),"span walk refused");return out;});
}
}
