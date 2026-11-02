#include "bench.hpp"
#include <array>
#include <cstring>
#include <deque>
#include <vector>

namespace {
using Word = std::uint64_t;
using Byte = std::uint8_t;
using Move = bool (*)(const Byte *, Word, Byte *, Word, Word, Word, Word, Word, Word, Word, Word *);
struct Shape { std::string_view name; Word width, count, planes, held; };
constexpr Shape shapes[] = {{"stream",4,1,1,4},{"frame",8,1,1,4},{"s16-97",4,97,1,0},
                            {"s16-1024",4,1024,1,0},{"fltp-97",4,97,2,0},{"fltp-1024",4,1024,2,0}};

struct Exchange {
    Shape shape;
    Word capacity, head, write;
    std::vector<std::vector<Byte>> rings, sources, outputs;
    Exchange(Shape s, Word seed) : shape(s), capacity(s.held ? 8 : 2*s.count+1), head(capacity-1),
        write((head+s.held)%capacity), rings(s.planes, std::vector<Byte>(capacity*s.width)),
        sources(s.planes, std::vector<Byte>(s.count*s.width)), outputs(s.planes, std::vector<Byte>(s.count*s.width)) {
        for (Word p=0;p<s.planes;++p)
            for (Word i=0;i<sources[p].size();++i) sources[p][i] = Byte(i*27+i/17+p*37+seed);
    }
    Word run(Move move, Word step) {
        Word next_write=0,next_head=0,result=0;
        for (Word p=0;p<shape.planes;++p) {
            auto &ring=rings[p], &src=sources[p], &out=outputs[p];
            src[0] = Byte(step+17+p);
            bench::require(move(src.data(),src.size(),ring.data(),ring.size(),shape.width,capacity,write,
                                shape.held,shape.count,1,&next_write),"FIFO write refused");
            bench::require(move(ring.data(),ring.size(),out.data(),out.size(),shape.width,capacity,head,
                                shape.held+shape.count,shape.count,0,&next_head),"FIFO read refused");
            result = result*257 + out[step%out.size()];
        }
        head=next_head; write=next_write;
        return result;
    }
};
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    auto move = reinterpret_cast<Move>(symbol);
    const auto it = std::find_if(std::begin(shapes),std::end(shapes),[&](auto s){ return s.name==settings.shape; });
    require(it!=std::end(shapes),"unknown FIFO exchange");
    auto s=*it;
    Exchange checked(s,settings.seed);
    std::vector<std::deque<Byte>> expected(s.planes,std::deque<Byte>(s.held*s.width));
    for (Word i=0;i<12;++i) {
        checked.run(move,i);
        for (Word p=0;p<s.planes;++p) {
            expected[p].insert(expected[p].end(),checked.sources[p].begin(),checked.sources[p].end());
            for (Byte byte : checked.outputs[p]) {
                require(byte==expected[p].front(),"FIFO returned different bytes across wrap");
                expected[p].pop_front();
            }
        }
    }
    Byte byte=23;
    Word end=UINT64_MAX;
    require(!move(&byte,1,&byte,1,1,1,0,1,1,1,&end) && end==UINT64_MAX && byte==23,"full FIFO write mutated state");
    require(!move(&byte,1,&byte,1,1,1,0,0,1,0,&end) && end==UINT64_MAX,"empty FIFO read succeeded");
    Exchange timed(s,settings.seed);
    return measure(settings,[&](Word i){ return timed.run(move,i); });
}
