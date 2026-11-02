#include "bench.hpp"
#include "views.hpp"
#include <vector>
using namespace format;
using Kernel=bool (*)(const Byte *,std::size_t,Byte *,std::size_t,Word,Word,Word,Word,Word,Word,Word,Word *,Word *,Word *);
bench::Sample bench::exercise(void *symbol,const Settings &s) {
    const auto f=reinterpret_cast<Kernel>(symbol); const Word count=s.shape=="128" ? 128 : 16384;
    std::vector<Byte> lengths, index(count*24,0xa5), expected(index);
    Word pos=0,used=0,total=0,duration=0;
    for(Word i=0;i<count;++i) {
        for(unsigned j=0;j<8;++j) {
            expected[24*i+j]=pos>>(8*j); expected[24*i+8+j]=(i*4096)>>(8*j);
        }
        if((i&15)==15) {lengths.push_back(0x81); lengths.push_back(0x37); pos+=183;}
        else {lengths.push_back(19); pos+=19;}
    }
    auto build=[&]{ return f(lengths.data(),lengths.size(),index.data(),index.size(),count,24,0,0,4096,0,0,&used,&total,&duration); };
    require(build() && index==expected && used==count && total==pos && duration==4096*count,"CAF index entries or extent");
    Word a=93,b=94,c=95; std::array<Byte,24> short_index{};
    require(!f(nullptr,0,short_index.data(),24,1,24,0,0,4096,0,0,&a,&b,&c) && a==93 && b==94 && c==95,"short descriptor published CAF extent");
    return measure(s,[&](Word){return build()+used+total+duration+index[24*(count-1)];});
}
