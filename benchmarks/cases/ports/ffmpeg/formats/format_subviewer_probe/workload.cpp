#include "corpus.hpp"
#include <string_view>
using namespace format;
using Kernel=bool (*)(const Byte *,std::size_t,Word,Word *,Word *);
bench::Sample bench::exercise(void *symbol,const Settings &s){
    const auto f=reinterpret_cast<Kernel>(symbol);std::vector<Frame<2>> corpus;
    auto add=[&](std::string_view prefix,Word n,Word score,Word effect){std::vector<Byte>b(prefix.begin(),prefix.end());b.resize(n,'x');corpus.push_back({b,{score,effect}});};
    add("[INFORMATION]",369,33,0);add("\xef\xbb\xbf[INFORMATION]",16,33,0);add("[INFORMATIO",11,0,0);
    std::string_view event="00:01:00.10,00:02:00.20";add(event,event.size()+1,50,0);add(event,event.size(),0,0);
    add("00:01:00.10,00:",15,0,1);add("",0,0,1);
    return parse(s,corpus,[&](const auto &r,const auto &o){return f(r.bytes.data(),r.bytes.size(),UINT64_MAX,o[0],o[1]);});
}
