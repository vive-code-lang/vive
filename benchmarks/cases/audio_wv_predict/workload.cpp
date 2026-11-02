// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <fstream>
#include <iterator>
#include <vector>
using Byte=std::uint8_t;using Word=std::uint64_t;
bench::Sample bench::exercise(void *symbol,const Settings &settings) {
    using Fn=bool(*)(Byte*,size_t,const Byte*,size_t,Byte*,size_t,Word,Word,Word,Word,Word*);
    const auto run=reinterpret_cast<Fn>(symbol);
    std::ifstream file(std::string(settings.shape)+".bin",std::ios::binary);
    const std::vector<Byte> bytes{std::istreambuf_iterator<char>(file),{}};
    require(bytes.size()>=24,"missing WavPack trace");
    auto word=[&](size_t at){return Word(bytes[at])|(Word(bytes[at+1])<<8)|(Word(bytes[at+2])<<16)|(Word(bytes[at+3])<<24);};
    const Word terms=word(0),stereo=word(4),narrow=word(8),joint=word(12),count=word(16),want_crc=word(20);
    const size_t size=80*terms,len=4*(1+stereo)*count;
    require(bytes.size()==24+2*size+2*len,"incomplete WavPack trace");
    const Byte *initial=bytes.data()+24,*res=initial+size,*pcm=res+len,*final=pcm+len;
    std::vector<Byte> state(initial,initial+size),out(len+8,0xbd);Word crc=19;
    auto call=[&](size_t n,size_t r,size_t cap){return run(state.data(),n,res,r,out.data(),cap,terms,stereo,narrow,joint,&crc);};
    require(!call(size-1,len,len)&&!call(size,len-1,len)&&!call(size,len,len-1)&&crc==19,"bad predictor extent admitted");
    require(std::equal(state.begin(),state.end(),initial)&&std::all_of(out.begin(),out.end(),[](Byte b){return b==0xbd;}),"refused input mutated");
    require(call(size,len,len)&&crc==want_crc,"WavPack block CRC mismatch");
    require(std::equal(out.begin(),out.begin()+len,pcm)&&std::equal(state.begin(),state.end(),final),"stock PCM or final predictor state mismatch");
    require(std::all_of(out.begin()+len,out.end(),[](Byte b){return b==0xbd;}),"PCM plane overrun");
    return measure(settings,[&](Word i){
        std::copy_n(initial,size,state.begin());
        call(size,len,len);
        return crc+out[(i+settings.seed)%len]+state[i%size];
    });
}
