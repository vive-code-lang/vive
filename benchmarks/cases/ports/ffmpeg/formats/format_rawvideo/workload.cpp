#include "bench.hpp"
#include "views.hpp"
#include "raw_host.h"
#include <vector>
using namespace format;
using Kernel=bool (*)(Word,const Byte *,std::size_t,Word,Word,Word,Word,Word,Word *,Word *,Word *);
bench::Sample bench::exercise(void *symbol,const Settings &s){
    const auto f=reinterpret_cast<Kernel>(symbol);const bool padded=s.shape.find("padded")!=std::string::npos,wide=s.shape.find("1920")!=std::string::npos;
    const Word w=wide?1920:320,h=wide?1080:180;std::vector<Byte> wire,expected;std::array<Byte,36> plan{};
    for(unsigned plane=0;plane<3;++plane){const Word width=plane?w/2:w,rows=plane?h/2:h,stride=width+(padded?(plane?32:64):0);
        for(unsigned field=0;field<3;++field){Word v=std::array<Word,3>{width,stride,rows}[field];for(unsigned b=0;b<4;++b)plan[12*plane+4*field+b]=v>>(8*b);}
        for(Word y=0;y<rows;++y){for(Word x=0;x<width;++x){Byte b=(plane*67+(x%251)*19)%251;expected.push_back(b);wire.push_back(b);}wire.insert(wire.end(),stride-width,0xfd);}
    }
    std::vector<Byte> output(expected.size(),0xa5);RawJob j{wire.data(),output.data(),wire.size(),output.size(),17*wire.size(),0,0,0};
    Word pts=0,status=0,corrupt=0;
    auto packet=[&]{j.cursor=j.rows=j.skips=0;return f(reinterpret_cast<Word>(&j),plan.data(),36,3,output.size(),wire.size(),padded,541478725,&pts,&status,&corrupt);};
    require(packet() && pts==17 && !status && !corrupt && output==expected && j.cursor==wire.size() &&
            j.rows==(padded?2*h:0) && j.skips==j.rows,"rawvideo plane layout, packet bytes or AVIO calls");
    if(padded){j.n=w+64+3;require(packet() && corrupt==1 && !status && output[w]==0 && output.back()==0,"truncated rawvideo row");j.n=wire.size();}
    return measure(s,[&](Word i){return packet()+pts+status+corrupt+output[(i+s.seed)%output.size()];});
}
