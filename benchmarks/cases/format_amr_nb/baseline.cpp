#include "views.hpp"
using namespace format;
namespace {
bool probe(const Byte *p,std::size_t n,Word *score,bool wide){
    static constexpr unsigned sizes[2][10]={{13,14,16,18,20,21,27,32,6,0},{18,24,33,37,41,47,51,59,61,6}};
    if(!admit(read(p,n),out(score)))return false;
    std::size_t good=0,bad=0;
    for(std::size_t at=0;at<n;){Byte toc=p[at];unsigned mode=(toc>>3)&15;
        if((toc&7)!=4 || mode>=9+unsigned(wide)){++bad;good=0;++at;continue;}
        const auto end=at+sizes[wide][mode];bool different=end>n;
        if(!different){const Word repeated=Word(toc)*0x0101010101010101ull;std::size_t i=at+1;
            for(;end-i>=8;i+=8){Word chunk;std::memcpy(&chunk,p+i,8);if(chunk!=repeated){different=true;break;}}
            for(;!different && i<end;++i)different=p[i]!=toc;
        }
        if(different)++good;at=end;
    }
    *score=good>100 && bad<(good>>4) ? 26 : 0;return true;
}
}
extern "C" bool cpp_format_amr_nb(const Byte *p,std::size_t n,Word *score){return probe(p,n,score,false);}
extern "C" bool cpp_format_amr_wb(const Byte *p,std::size_t n,Word *score){return probe(p,n,score,true);}
