// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "batches.hpp"
#include <array>
#include <fstream>
#include <vector>
using B=uint8_t;using W=uint64_t;
struct Model{std::vector<B> source;std::array<B,1192> before,after;W key,start,next;};
static W le(const B *p,int n){W v=0;for(int i=0;i<n;++i)v|=W(p[i])<<(8*i);return v;}
bench::Sample bench::exercise(void *symbol,const Settings &settings){
    using Fn=bool(*)(const B*,size_t,B*,size_t,W,W,W*);auto fn=reinterpret_cast<Fn>(symbol);
    std::ifstream input("models.bin",std::ios::binary);std::array<B,22> header;std::vector<Model> rows;
    while(input.read(reinterpret_cast<char*>(header.data()),header.size())){
        Model r;r.key=header[0];r.start=le(&header[6],8);r.next=le(&header[14],8);r.source.resize(le(&header[4],2));
        r.before.fill(0xa5);r.after.fill(0xa5);r.after[7]=header[2];r.after[8]=header[3];
        input.read(reinterpret_cast<char*>(r.source.data()),r.source.size());
        input.read(reinterpret_cast<char*>(r.before.data()+128),1056);input.read(reinterpret_cast<char*>(r.after.data()+128),1056);
        require(bool(input),"truncated VP8 token model capture");
        if(r.key)r.before.fill(0xa5);
        if((settings.shape=="key")==bool(r.key))rows.push_back(std::move(r));
    }
    require(rows.size()>1,"missing VP8 token model cohort");
    auto call=[&](const Model &r,std::array<B,1192> &buf,size_t cap,W *next){
        return fn(r.source.data(),r.source.size(),buf.data(),cap,r.start,r.key,next);
    };
    for(auto &r:rows){
        auto buf=r.before;W next=0xfeed;
        require(call(r,buf,1184,&next)&&next==r.next&&buf==r.after,"stock VP8 token model, skip probability or range cursor differs");
        buf=r.before;next=0xfeed;require(!call(r,buf,1183,&next)&&buf==r.before&&next==0xfeed,"short VP8 model changed state");
    }
    struct Slot{const Model *row;std::array<B,1192> buf;};std::array<Slot,32> slots;
    return video::batches(settings,32,[&](size_t j,W i){auto &s=slots[j];s.row=&rows[i%rows.size()];s.buf=s.row->before;},
        [&](size_t j){auto &s=slots[j];W next;require(call(*s.row,s.buf,1184,&next),"VP8 token model refused");return next+s.buf[8];});
}
