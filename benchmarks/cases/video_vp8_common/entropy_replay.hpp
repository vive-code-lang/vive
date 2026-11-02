// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#pragma once
#include "batches.hpp"
#include <array>
#include <fstream>
#include <vector>
namespace vp8_replay {
using B=std::uint8_t;using W=std::uint64_t;
struct State{std::array<B,32> block;std::array<B,4> top,left;};
struct Snapshot{
    std::array<B,128> src;std::array<B,6> header;
    State before,after;W high,count,code,range,progress;
};
template<size_t N>void read(std::ifstream &f,std::array<B,N> &out){
    f.read(reinterpret_cast<char*>(out.data()),N);bench::require(f.good(),"truncated VP8 entropy snapshot");
}
inline W word(std::ifstream &f){std::array<B,8> b;read(f,b);W v=0;for(int i=0;i<8;++i)v|=W(b[i])<<(8*i);return v;}
template<int Operation>
bench::Sample exercise(void *symbol,const bench::Settings &settings){
    static constexpr std::string_view names[]={"empty","sparse","dense","key","inter","zero","small","large"};
    std::ifstream tables("tables.bin",std::ios::binary),file("entropy.bin",std::ios::binary);
    bench::require(bool(tables)&&bool(file),"missing VP8 entropy replay");
    std::array<B,3077> probs;read(tables,probs);std::vector<Snapshot> rows;
    for(int family=0;family<8;++family)for(int i=0;i<16;++i){
        Snapshot s{};read(file,s.header);read(file,s.src);
        s.high=word(file);s.count=word(file);s.code=word(file);
        read(file,s.before.top);read(file,s.before.left);read(file,s.after.top);read(file,s.after.left);read(file,s.after.block);
        s.before.block.fill(0xa5);s.range=word(file);s.progress=word(file);
        bench::require(s.header[0]==family,"invalid VP8 entropy capture class");
        if(settings.shape==names[family])rows.push_back(s);
    }
    bench::require(rows.size()==16,"incomplete VP8 entropy corpus");
    using Token=bool(*)(const B*,size_t,const B*,size_t,B*,size_t,W,W,W,W,W,W,W,W*,W*);
    using Mode=bool(*)(const B*,size_t,B*,size_t,B*,size_t,B*,size_t,W,W,W,W,W*,W*);
    using Motion=bool(*)(const B*,size_t,const B*,size_t,W,W,W,W*,W*);
    auto call=[&](const Snapshot &s,State &v,W &range,W &progress,bool short_buffer){
        if constexpr(Operation==0){
            return reinterpret_cast<Token>(symbol)(s.src.data(),128,probs.data()+528*s.header[5],528,v.block.data(),short_buffer?31:32,
                s.high,s.count,s.code,s.header[1],s.header[2],s.header[3],s.header[4],&range,&progress);
        }else if constexpr(Operation==1){
            return reinterpret_cast<Mode>(symbol)(s.src.data(),128,v.block.data(),short_buffer?15:16,v.top.data(),4,v.left.data(),4,
                s.high,s.count,s.code,s.header[0]==3,&range,&progress);
        }else{
            return reinterpret_cast<Motion>(symbol)(s.src.data(),128,probs.data()+4*528+(s.header[5]%2)*19,short_buffer?18:19,
                s.high,s.count,s.code,&range,&progress);
        }
    };
    for(auto &s:rows){
        auto v=s.before;W r=0xfeed,p=0xfeed;
        bench::require(call(s,v,r,p,false)&&r==s.range&&p==s.progress,"stock VP8 range cursor or decoded value differs");
        bench::require(v.block==s.after.block&&v.top==s.after.top&&v.left==s.after.left,"stock VP8 coefficients, modes or neighbors differ");
        r=p=0xfeed;
        bench::require(!call(s,v,r,p,true)&&r==0xfeed&&p==0xfeed&&v.block==s.after.block&&v.top==s.after.top&&v.left==s.after.left,
                       "short VP8 entropy input changed state");
    }
    struct Slot{const Snapshot *snap;State state;};std::array<Slot,64> slots;
    return video::batches(settings,64,[&](size_t j,W i){auto &slot=slots[j];slot.snap=&rows[i%16];slot.state=slot.snap->before;},
        [&](size_t j){W r,p;auto &slot=slots[j];bench::require(call(*slot.snap,slot.state,r,p,false),"VP8 entropy replay refused");
            return r+p+slot.state.block[0];});
}
}
