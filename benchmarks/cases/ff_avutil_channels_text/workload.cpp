#include "bench.hpp"
#include "channel_table.hpp"
#include <array>
#include <cstring>
namespace {
using W=std::uint64_t;
using Render=bool(*)(const std::uint8_t*,W,const std::uint8_t*,W,W,W,W,std::uint8_t*,W,W*);
constexpr std::int32_t known[]={0,1,2,3,9,10,12,17,29,32,35,36,38,42,61,62};
constexpr std::int32_t others[]={-1,-100,INT32_MIN,INT32_MAX,18,63,100,511,512,768,1024,1025,1536,2047,2048,10000};
std::string expected(std::int32_t id,bool description) {
    auto field=[&](ChannelName n){return std::string(description?n.description:n.name);};
    if(id>=0 && static_cast<unsigned>(id)<std::size(channels) && channels[id].name[0]) return field(channels[id]);
    if(id==-1)return field(special_channels[0]);
    if(id==768)return field(special_channels[1]);
    if(id==512)return field(special_channels[2]);
    bool ambi=id>=1024&&id<2048;
    return field(special_channels[ambi?4:3])+std::to_string(ambi?id-1024:id);
}
}
bench::Sample bench::exercise(void *symbol,const Settings &s) {
    auto render=reinterpret_cast<Render>(symbol);
    std::array<std::uint8_t,65> buf{};
    auto invoke=[&](std::int32_t id,bool desc,W size,W &n) {
        return render(reinterpret_cast<const std::uint8_t*>(channels),sizeof channels,
            reinterpret_cast<const std::uint8_t*>(special_channels),sizeof special_channels,sizeof(ChannelName),
            desc?offsetof(ChannelName,description):0,static_cast<std::uint32_t>(id),buf.data(),size,&n);
    };
    for(auto group:{known,others}) for(unsigned i=0;i<16;++i) for(bool desc:{false,true}) {
        W n=UINT64_MAX;buf.fill(0xa5);auto gold=expected(group[i],desc);
        require(invoke(group[i],desc,64,n) && n==gold.size() && !std::memcmp(buf.data(),gold.data(),n) && buf[n]==0xa5,
                "rendered channel bytes or written extent differ");
    }
    W n=UINT64_MAX;buf.fill(0xa5);
    require(!invoke(0,false,1,n) && n==UINT64_MAX && buf[1]==0xa5,"short channel output crossed its extent");
    bool desc=s.shape.substr(0,8)=="describe";
    const auto *ids=s.shape.find("known")!=std::string_view::npos?known:others;
    return measure(s,[&](W i){W count=0;require(invoke(ids[(i+s.seed)%16],desc,64,count),"channel render refused");return count*257+buf[0]+buf[count-1];});
}
