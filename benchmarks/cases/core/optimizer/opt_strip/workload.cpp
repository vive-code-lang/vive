#include "opt_driver.hpp"
namespace bench {
using opt::Word;
using Fn=bool (*)(const uint8_t*,size_t,const uint8_t*,size_t,Word,Word,Word,Word*,Word*,Word*,Word*);
Sample exercise(void *symbol,const Settings &s) {
    auto fn=reinterpret_cast<Fn>(symbol);
    auto a=opt::bytes(130,s.seed),b=opt::bytes(130,s.seed+19);
    for (size_t right:{0,1,63,130}) {
        Word status,value,next,last,expected=s.seed,x=0,i=0;
        for (;i<128;i+=2) {
            x=a[i]+256*Word(a[i+1]);
            if(i+2>right) break;
            expected+=x*(Word(b[i])*256+b[i+1]);
        }
        require(fn(a.data(),130,b.data(),right,0,126,s.seed,&status,&value,&next,&last),"strip rejected");
        require(status==(i==128) && next==i && last==x && value==Word(int64_t(int32_t(expected))),"strip result or failure prefix");
    }
    return measure(s,[&](Word i){Word ok,out,next,last;require(fn(a.data(),130,b.data(),130,i&1,126+(i&1),s.seed,&ok,&out,&next,&last) && ok,"complete strip refused");return out^next^last;});
}
}
