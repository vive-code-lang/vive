#include "bench.hpp"
#include "views.hpp"
#include <string>
using namespace format;
using Kernel=bool (*)(const Byte *,std::size_t,const Byte *,std::size_t,Word *,Word *);
bench::Sample bench::exercise(void *symbol,const Settings &s){
    const auto f=reinterpret_cast<Kernel>(symbol);
    std::array<std::string,3> keys{std::string(31,'k'),"title","artist"}, values{std::string(1023,'v'),"after a refill","second"};
    Word ks=0,vs=0; auto fields=[&](std::size_t i){return f(reinterpret_cast<const Byte *>(keys[i].c_str()),keys[i].size()+1,reinterpret_cast<const Byte *>(values[i].c_str()),values[i].size()+1,&ks,&vs);};
    for(unsigned i=0;i<3;++i) require(fields(i) && ks==keys[i].size()+1 && vs==values[i].size()+1,"CAF dictionary field length");
    return measure(s,[&](Word i){return fields((i+s.seed)%3)+ks+vs;});
}
