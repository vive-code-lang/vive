#include "bench.hpp"
#include "views.hpp"
#include <algorithm>
#include <vector>
using namespace format;
using Kernel=bool (*)(const Byte *,std::size_t,Word,Word,Word,Word,Word,Byte *,std::size_t);
bench::Sample bench::exercise(void *symbol,const Settings &s){
    const auto f=reinterpret_cast<Kernel>(symbol);const bool wide=s.shape!="nb-61",complete=s.shape=="wb-complete";
    const Word chunk=complete?1024:wide?1:61,missing=Word(0)-100;
    const std::array<Word,16> widths=wide?std::array<Word,16>{18,24,33,37,41,47,51,59,61,6,1,1,1,1,1,1}:std::array<Word,16>{13,14,16,18,20,21,27,32,6,1,1,1,1,1,1,1};
    std::vector<Byte> media;std::vector<Word> ends;
    for(unsigned i=0;i<64;++i){auto at=media.size();media.resize(at+widths[i%16],0x55);media[at]=(i%2)*128+(i%16)*8+4;ends.push_back(media.size());}
    struct Call {Word pos,n; std::array<Word,7> expected;};std::vector<Call> calls;
    Word frame=0,sum=0,count=0,rate=0;
    for(Word start=0;start<media.size();start+=chunk){
        const Word limit=std::min<Word>(start+chunk,media.size());Word at=start;
        while(at<limit){Word n=limit-at,next=n,carry=0;
            if(!complete){const Word boundary=ends[frame];if(boundary>=limit){next=missing;carry=boundary-limit+1;}
                else{next=boundary-at;sum+=next;++count;rate=(sum/count)*400;++frame;}}
            calls.push_back({at,n,{next,wide?320u:160u,rate,0,carry,sum,count}});
            at+=next==missing?n:next;
        }
    }
    std::array<Byte,56> state{};
    auto read=[&](unsigned i){Word value=0;for(unsigned j=0;j<8;++j)value|=Word(state[i*8+j])<<(8*j);return value;};
    auto step=[&](const Call &c){return f(media.data()+c.pos,c.n,wide,1,complete,missing,read(2),state.data(),state.size());};
    for(const auto &c:calls){require(step(c),"AMR parser refused a fragment");for(unsigned i=0;i<7;++i)require(read(i)==c.expected[i],"incorrect AMR fragment state");}
    return measure(s,[&](Word){state.fill(0);Word total=0;for(const auto &c:calls){total+=step(c)+read(0);}return total+read(5)+read(6);});
}
