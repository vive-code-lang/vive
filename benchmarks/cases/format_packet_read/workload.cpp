#include "bench.hpp"
#include "views.hpp"
#include "packet_read.h"
#include <algorithm>
#include <vector>
using namespace format;
using Kernel=bool (*)(Word,Word,Word,Word,Word *);
bench::Sample bench::exercise(void *symbol,const Settings &s){
    const auto f=reinterpret_cast<Kernel>(symbol);std::vector<Byte> data(65536),out(16384);
    for(unsigned i=0;i<data.size();++i)data[i]=i&255;
    PcmInput io{data.data(),data.size(),0};PcmPacket packet{out.data(),0,0,31};Word status=0;
    auto read=[&](Word mask){return f(reinterpret_cast<Word>(&io),reinterpret_cast<Word>(&packet),16384,mask,&status);};
    for(unsigned n:{0,1,4,16384}){io.length=n;io.position=0;packet.stream=31;packet.flags=99;
        require(read(2) && status==(n?n:Word(0)-541478725) && packet.stream==0 && !packet.flags && packet.size==n &&
                io.position==n && std::equal(out.begin(),out.begin()+n,data.begin()),"raw PCM read or publication");
    }
    io.length=1;io.position=0;require(read(0)&&packet.flags==2,"preserved short-packet flag");io.length=data.size();
    return measure(s,[&](Word i){io.position=((i+s.seed)&3)*16384;return read(2)+status+packet.flags+out[i&16383];});
}
