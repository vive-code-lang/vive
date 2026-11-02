#include "corpus.hpp"
#include <string_view>
using namespace format;
using Kernel=bool (*)(const Byte *,std::size_t,Word *);
bench::Sample bench::exercise(void *symbol,const Settings &s){
    const auto f=reinterpret_cast<Kernel>(symbol);std::vector<Frame<1>> corpus;
    auto add=[&](std::string_view prefix,Word n,Word expected){std::vector<Byte>b(prefix.begin(),prefix.end());b.resize(n,'x');corpus.push_back({b,{expected}});};
    add("<window",294,50);add("<WINDOW",7,50);add("<WiNdOw",7,50);add("<windo",6,0);add("<windox",7,0);add("window",6,0);add("",0,0);
    return parse(s,corpus,[&](const auto &r,const auto &o){return f(r.bytes.data(),r.bytes.size(),o[0]);});
}
