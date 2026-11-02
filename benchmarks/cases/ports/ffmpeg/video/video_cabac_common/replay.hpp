// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#pragma once
#include "batches.hpp"
#include <array>
#include <fstream>
#include <vector>
namespace cabac_replay {
using B=std::uint8_t;using W=std::uint64_t;
using States=std::array<B,1024>;
struct Frame {
    States states;
    std::array<B,12> rc;
    std::array<B,120> nnz;
    std::array<B,256> coefficients;
    std::array<B,16> order;
};
struct Capture {
    Frame before,after;
    std::array<B,128> src;
    std::array<B,16> scan;
    std::array<B,64> factors;
    int shape,field,wide,ctx;W output;
};
template<size_t N>void take(std::ifstream &stream,std::array<B,N> &data){
    stream.read(reinterpret_cast<char*>(data.data()),data.size());bench::require(stream.good(),"truncated native CABAC capture");
}
inline W readword(const B *p,size_t n){W v=0;for(size_t i=0;i<n;++i)v|=W(p[i])<<(8*i);return v;}
inline std::vector<Capture> read(std::string_view shape,std::array<B,1280> &tables){
    static constexpr std::string_view names[]={"zero","positive","quad","coded","continue","end"};
    std::ifstream f("cabac-capture.bin",std::ios::binary);bench::require(bool(f),"missing CABAC capture");take(f,tables);
    std::array<States,32> bases;std::vector<Capture> captures;
    for(int family=0;family<6;++family)for(int i=0;i<32;++i){
        Capture c{};std::array<B,4> header;take(f,header);c.shape=header[0];c.field=header[1];c.wide=header[2];c.ctx=header[3];
        bench::require(c.shape==family,"unexpected CABAC capture class");take(f,c.src);
        if(family==0)take(f,bases[i]);
        c.before.states=bases[i];c.after.states=bases[i];
        std::array<B,2> size;take(f,size);
        for(size_t k=0;k<readword(size.data(),2);++k){std::array<B,3> change;take(f,change);
            auto j=readword(change.data(),2);bench::require(j<1024,"bad CABAC probability index");c.after.states[j]=change[2];}
        take(f,c.before.rc);take(f,c.after.rc);take(f,c.before.nnz);take(f,c.after.nnz);
        take(f,c.scan);take(f,c.factors);take(f,c.after.coefficients);take(f,c.after.order);
        std::array<B,8> result;take(f,result);c.output=readword(result.data(),8);
        c.before.order.fill(0xa5);
        if(shape==names[family])captures.push_back(c);
    }
    bench::require(captures.size()==32,"missing CABAC replay class");
    return captures;
}
template<bool Skip>
bench::Sample exercise(void *symbol,const bench::Settings &settings){
    std::array<B,1280> table;
    auto captures=read(settings.shape,table);
    using S=bool(*)(const B*,size_t,const B*,size_t,B*,size_t,W,W,W,W,W*);
    using R=bool(*)(const B*,size_t,const B*,size_t,B*,size_t,B*,size_t,const B*,size_t,const B*,size_t,
                    B*,size_t,B*,size_t,B*,size_t,W,W,W,W*);
    auto call=[&](const Capture &c,Frame &frame,W &out,size_t states){
        if constexpr(Skip){
            return reinterpret_cast<S>(symbol)(c.src.data(),128,table.data(),1280,frame.states.data(),states,
                readword(c.before.rc.data(),4),readword(c.before.rc.data()+4,4),readword(c.before.rc.data()+8,4),c.ctx,&out);
        }else{
            const bool group=c.shape==2;const size_t bytes=(32u<<c.wide)*(group?4:1);
            return reinterpret_cast<R>(symbol)(c.src.data(),128,table.data(),1280,frame.states.data(),states,
                frame.rc.data(),12,c.scan.data(),16,c.factors.data(),64,frame.coefficients.data(),bytes,
                frame.order.data(),16,frame.nnz.data(),120,c.field,c.wide,group,&out);
        }
    };
    for(auto &c:captures){
        auto frame=c.before;W out=0xfeed;
        bench::require(call(c,frame,out,1024)&&out==c.output&&frame.states==c.after.states,"stock CABAC decision or probabilities differ");
        if constexpr(!Skip){
            bench::require(frame.rc==c.after.rc,"stock CABAC arithmetic cursor differs");
            bench::require(frame.coefficients==c.after.coefficients,"stock CABAC coefficients differ");
            bench::require(frame.order==c.after.order,"stock CABAC significant positions differ");
            bench::require(frame.nnz==c.after.nnz,"stock CABAC neighbor counts differ");
        }
        const auto previous=frame;out=0xfeed;
        bench::require(!call(c,frame,out,1023)&&out==0xfeed&&frame.states==previous.states&&frame.rc==previous.rc&&
                       frame.coefficients==previous.coefficients&&frame.order==previous.order&&frame.nnz==previous.nnz,
                       "short CABAC probability array changed decoder state");
    }
    struct Slot {const Capture *capture;Frame frame;};
    std::array<Slot,64> slots;
    return video::batches(settings,slots.size(),[&](size_t j,W i){
        auto &s=slots[j];s.capture=&captures[i%captures.size()];s.frame=s.capture->before;
    },[&](size_t j){auto &s=slots[j];W out;bench::require(call(*s.capture,s.frame,out,1024),"CABAC replay refused");
        return out+s.frame.states[s.capture->ctx]+s.frame.coefficients[j%32];});
}
}
