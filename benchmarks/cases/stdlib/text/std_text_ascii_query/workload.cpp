#include "fixture.hpp"
bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using Kernel=bool(*)(const Byte*,std::size_t,const Byte*,std::size_t,Word,Word*);
    auto kernel=reinterpret_cast<Kernel>(symbol);
    auto shape=text_shape(settings.shape);
    constexpr std::array<std::string_view,6> kinds{"equal","folded","late-mismatch","late-unicode","early-unicode","early-mismatch"};
    auto kind=text_index(shape.input,kinds);
    Word mode=shape.action=="classify"?0:1, expected=1;
    std::vector<Byte> left(shape.bytes),right(shape.bytes);
    for (std::size_t i=0;i<left.size();++i) {
        left[i]=Byte('a'+i%26);
        right[i]=kind==1?Byte(left[i]-32):left[i];
    }
    if (kind==2 || kind==5) { right[kind==2?right.size()-1:0]='!'; expected=mode==0; }
    if (kind==3 || kind==4) {
        auto pos=kind==3?left.size()-2:0;
        left[pos]=right[pos]=0xc3;
        left[pos+1]=0x89; right[pos+1]=kind==3?0xa9:0x89;
        expected=mode==1 && kind==4;
    }
    auto call=[&](Word action) {
        Word out=0;
        require(kernel(left.data(),left.size(),right.data(),right.size(),action,&out),"ASCII query refused");
        return out;
    };
    return marked_text(settings,[&]{return call(mode);},call,[&](Word result){require(result==expected,"wrong ASCII query");});
}
