#include "opt_driver.hpp"
namespace bench {
using opt::Word;
static Word oracle(const std::vector<Word>& data) {
    auto request=data[0],src=data[1],dst=data[2];
    auto stop=std::min(request,std::min(src,dst));
    Word reason=stop==request ? 0 : stop==src ? 1 : 2;
    auto mixed=[&](Word i){return data[3+i]*3+7;};
    Word last=reason==2 ? mixed(stop) : stop ? mixed(stop-1) : 0;
    Word digest=(reason*1000003+stop)*33^last;
    for(Word i=0;i<stop;++i) digest=digest*33^mixed(i);
    return digest;
}
Sample exercise(void *symbol,const Settings &s) {
    auto fn=reinterpret_cast<bool (*)(const Word*,size_t,Word*)>(symbol);
    std::array<std::vector<Word>,8> corpus;
    for(Word i=0;i<corpus.size();++i) {
        auto &data=corpus[i];data=opt::words(260,s.seed+i);data[0]=s.shape=="short" ? 257 : 256;
        data[1]=257;data[2]=256;const auto original=data;Word out;
        require(fn(data.data(),data.size(),&out) && out==oracle(data) && original==data,"transform stop reason or digest");
    }
    Word data[]={1,8,4,9},out=91;
    require(!fn(data,4,&out) && out==91,"short source frame");
    return measure(s,[&](Word i){auto &v=corpus[i%8];Word value;require(fn(v.data(),v.size(),&value),"valid transform refused");return value;});
}
}
