#include "bench.hpp"
#include "channel_table.hpp"
#include <cstring>
namespace {
using W=std::uint64_t;
using Parse=bool(*)(const std::uint8_t*,W,const std::uint8_t*,W,W,W,W*,W*);
struct Input {const char *text;W id;};
constexpr Input known[]={{"FL",0},{"FR",1},{"FC",2},{"LFE",3},{"SL",9},{"SR",10},{"TFL",12},{"TBR",17},
                         {"DL",29},{"WR",32},{"LFE2",35},{"TSL",36},{"BFC",38},{"SSR",42},{"BIL",61},{"BIR",62}};
constexpr Input numeric[]={{"AMBI0",1024},{"AMBI7",1031},{"AMBI0x3ff",2047},{"AMBI1024",UINT32_MAX},
    {"AMBIjunk",1024},{"AMBI-1",UINT32_MAX},{"AMBI0311",1225},{"AMBI+8",1032},
    {"USR63",63},{"USR0",0},{"USR-1",UINT32_MAX},{"USR0x123",291},{"USR4294967296",0},
    {"USR09",UINT32_MAX},{"USR",0},{"USR+022",18}};
}
bench::Sample bench::exercise(void *symbol,const Settings &s) {
    auto parse=reinterpret_cast<Parse>(symbol);
    auto table=reinterpret_cast<const std::uint8_t *>(channels);
    auto invoke=[&](const Input &in,W &id,W &range) {
        return parse(reinterpret_cast<const std::uint8_t *>(in.text),std::strlen(in.text),table,sizeof channels,
                     sizeof(ChannelName),INT64_MAX,&id,&range);
    };
    for(auto *group:{known,numeric}) for(unsigned i=0;i<16;++i) {
        W id=0,range=0;require(invoke(group[i],id,range) && id==group[i].id && !range,"symbolic channel parse disagrees with FFmpeg corpus");
    }
    W id=UINT64_MAX,range=id;
    const char *overflow="USR2147483648";
    require(parse(reinterpret_cast<const std::uint8_t *>(overflow),std::strlen(overflow),table,sizeof channels,
                  sizeof(ChannelName),INT32_MAX,&id,&range) && id==INT32_MAX && range==1,
            "channel numeric overflow lost its ABI limit or ERANGE result");
    id=range=UINT64_MAX;
    require(!parse(table,1,table,sizeof channels,3,INT64_MAX,&id,&range) && id==UINT64_MAX && range==id,"bad channel stride changed output");
    require(s.shape=="known" || s.shape=="numeric","unknown channel parse shape");
    auto group=s.shape=="known"?known:numeric;
    return measure(s,[&](W i){W value=0,large=0;require(invoke(group[(i+s.seed)%16],value,large),"channel parse refused");return value+large;});
}
