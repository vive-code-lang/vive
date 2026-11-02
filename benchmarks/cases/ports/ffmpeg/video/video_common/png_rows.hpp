// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#pragma once
#include "batches.hpp"
#include <array>
#include <cstdlib>
#include <fstream>
#include <vector>
namespace video_png {
using B=std::uint8_t;using W=std::uint64_t;
struct Row {std::vector<B> previous,raw,encoded;unsigned kind;};
inline std::vector<Row> load(const bench::Settings &settings,bool interlaced){
    const bool noisy=settings.shape.rfind("noisy",0)==0;
    const int width=settings.shape.find("512")!=std::string_view::npos?512:128;
    std::ifstream file("png-scanlines.bin",std::ios::binary);bench::require(bool(file),"missing PNG corpus");
    std::vector<Row> rows;std::array<B,8> header;
    while(file.read(reinterpret_cast<char*>(header.data()),header.size())){
        const size_t n=header[6]+256u*header[7];
        Row row;row.kind=header[5];row.raw.resize(n);row.previous.resize(n);row.encoded.resize(n);
        file.read(reinterpret_cast<char*>(row.previous.data()),n);
        file.read(reinterpret_cast<char*>(row.raw.data()),n);
        bench::require(file.good(),"truncated PNG corpus");
        if(int(header[0]+256*header[1])!=width || header[2]!=noisy || header[3]!=interlaced)continue;
        for(size_t i=0;i<n;++i){
            int a=i<4?0:row.raw[i-4],b=row.previous[i],c=i<4?0:row.previous[i-4];
            int prediction=0;
            if(row.kind==1)prediction=a;
            if(row.kind==2)prediction=b;
            if(row.kind==3)prediction=(a+b)/2;
            if(row.kind==4){
                const int p=a+b-c;std::array<int,3> choices={a,b,c};
                prediction=*std::min_element(choices.begin(),choices.end(),[&](int x,int y){return std::abs(p-x)<std::abs(p-y);});
            }
            row.encoded[i]=row.raw[i]-prediction;
        }
        rows.push_back(std::move(row));
    }
    bench::require(rows.size()==(interlaced?35:20),"incomplete PNG scanline distribution");
    return rows;
}
template<bool Inplace>
bench::Sample exercise(void *symbol,const bench::Settings &settings){
    using I=bool(*)(const B*,size_t,B*,size_t,W,W,W*);
    using R=bool(*)(const B*,size_t,const B*,size_t,B*,size_t,W,W,W*);
    auto rows=load(settings,Inplace);
    auto call=[&](const Row &r,std::vector<B> &dst,size_t cap,W &out){
        if constexpr(Inplace)return reinterpret_cast<I>(symbol)(r.encoded.data(),r.encoded.size(),dst.data(),cap,r.kind,4,&out);
        else return reinterpret_cast<R>(symbol)(r.encoded.data(),r.encoded.size(),r.previous.data(),r.previous.size(),
                                               dst.data(),cap,r.kind,4,&out);
    };
    for(auto &r:rows){
        auto dst=r.previous;dst.resize(dst.size()+8,0xa5);
        auto expected=r.raw;expected.resize(expected.size()+8,0xa5);W written=0xfeed;
        bench::require(call(r,dst,r.raw.size(),written)&&written==r.raw.size()&&dst==expected,"PNG pixels differ");
        written=0xfeed;
        bench::require(!call(r,dst,r.raw.size()-1,written)&&written==0xfeed&&dst==expected,"short PNG output changed");
    }
    struct Slot{const Row *row;std::vector<B> dst;};
    constexpr size_t batch=64;std::array<Slot,batch> slots;
    for(auto &s:slots)s.dst.resize(2048);
    return video::batches(settings,batch,[&](size_t j,W i){
        auto &s=slots[j];s.row=&rows[i%rows.size()];
        if constexpr(Inplace)std::copy(s.row->previous.begin(),s.row->previous.end(),s.dst.begin());
    },[&](size_t j){auto &s=slots[j];W n;bench::require(call(*s.row,s.dst,s.row->raw.size(),n),"PNG scanline refused");
        return n+s.dst[j%n];});
}
}
