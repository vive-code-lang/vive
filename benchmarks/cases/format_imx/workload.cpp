#include "bench.hpp"
#include "views.hpp"
#include <vector>
using namespace format;
using Kernel=bool (*)(const Byte *,std::size_t,Byte *,std::size_t);
bench::Sample bench::exercise(void *symbol,const Settings &s){
    const auto f=reinterpret_cast<Kernel>(symbol);const std::array<Word,4> sizes{255,256,65535,65536};
    std::vector<Byte> source(65537),output(65556);for(Word i=0;i<source.size();++i)source[i]=i*29+7;
    const std::array<Byte,17> prefix{6,14,43,52,1,2,1,1,13,1,3,1,5,1,1,0,131};
    for(auto n:sizes){std::vector<Byte> expected(prefix.begin(),prefix.end());expected.insert(expected.end(),{Byte(n>>16),Byte(n>>8),Byte(n)});
        expected.insert(expected.end(),source.begin()+1,source.begin()+1+n);require(f(source.data()+1,n,output.data(),n+20) && std::equal(expected.begin(),expected.end(),output.begin()),"IMX key, length or payload");}
    output[0]=73;require(!f(source.data()+1,256,output.data(),275)&&output[0]==73,"short KLV destination");
    return measure(s,[&](Word i){Word n=sizes[(i+s.seed)&3];return f(source.data()+1,n,output.data(),n+20)+output[19]+output[19+n];});
}
