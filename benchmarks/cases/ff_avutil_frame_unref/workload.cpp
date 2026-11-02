#include "bench.hpp"
#include "frame.h"
namespace {
using W=std::uint64_t;
using Reset=bool(*)(W,W*);
AvView *view(W &released) {
    auto *storage=static_cast<AvStorage*>(std::malloc(sizeof(AvStorage)));
    *storage={1,static_cast<std::uint8_t*>(std::malloc(64)),&released};
    auto *v=static_cast<AvView*>(std::malloc(sizeof(AvView)));v->storage=storage;return v;
}
W lifecycle(Reset reset,W planes,bool verify) {
    W released=0,result=UINT64_MAX;AvFrameImage frame{};
    frame.count=planes>8?planes-8:0;
    if(frame.count) {frame.extra=static_cast<AvView**>(std::calloc(frame.count,sizeof(AvView*)));
                     frame.external_data=std::calloc(planes,sizeof(void*));frame.layout=std::malloc(16);}
    for(W i=0;i<planes;++i)(i<8?frame.fixed[i]:frame.extra[i-8])=view(released);
    if(planes) {frame.hardware=view(released);frame.opaque=view(released);
                frame.side=std::malloc(16);frame.metadata=std::malloc(16);frame.private_data=std::malloc(16);}
    bench::require(reset(reinterpret_cast<W>(&frame),&result) && !result,"frame reset refused");
    if(verify) {
        bench::require(released==planes+(planes?2:0) && !frame.count && !frame.extra && !frame.external_data &&
                       !frame.hardware && !frame.opaque && !frame.side && !frame.metadata && !frame.private_data &&
                       !frame.layout && frame.format==-1,"frame reset left a live owner or stale layout");
        for(auto *p:frame.fixed)bench::require(!p,"fixed frame plane survived reset");
        bench::require(reset(reinterpret_cast<W>(&frame),&result) && !result,"empty frame reset refused");
    }
    return released;
}
}
bench::Sample bench::exercise(void *symbol,const Settings &s) {
    auto reset=reinterpret_cast<Reset>(symbol);W result=UINT64_MAX;
    require(reset(0,&result)&&!result,"null frame reset refused");
    for(W n:{0,3,8,10})lifecycle(reset,n,true);
    W planes=s.shape=="video"?3:s.shape=="audio"?10:0;
    return measure(s,[&](W){return lifecycle(reset,planes,false);});
}
