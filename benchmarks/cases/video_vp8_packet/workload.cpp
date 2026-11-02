// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <array>
#include <fstream>
#include <sstream>
#include <vector>
using B=uint8_t;using W=uint64_t;
struct Row{std::vector<B> packet;std::array<W,8> words;std::array<B,72> expected;W count;};
static void load_hex(std::string_view hex,B *dst){if(hex=="-")return;
    for(size_t i=0;i<hex.size();i+=2)dst[i/2]=std::stoul(std::string(hex.substr(i,2)),nullptr,16);}
bench::Sample bench::exercise(void *symbol,const Settings &settings){
    using Fn=bool(*)(const B*,size_t,B*,size_t,W,W*,W*,W*,W*,W*,W*,W*,W*);
    auto fn=reinterpret_cast<Fn>(symbol);std::vector<Row> rows;std::ifstream file("packets.tsv");std::string line;
    while(std::getline(file,line)){
        std::istringstream in(line);unsigned clip;size_t size;std::string header,table;Row r{};
        in>>clip>>size>>header;for(int i=0;i<7;++i)in>>r.words[i];in>>r.count>>table;
        r.words[7]=8*r.count;r.packet.resize(size);size_t table_at=r.words[5]+r.words[6];load_hex(header,r.packet.data());load_hex(table,r.packet.data()+table_at);
        r.expected.fill(0xa5);size_t at=table_at+3*(r.count-1);
        for(size_t i=0;i<r.count;++i){size_t len;in>>len;for(int b=0;b<4;++b){r.expected[i*8+b]=at>>(8*b);r.expected[i*8+4+b]=len>>(8*b);}at+=len;}
        require(bool(in)&&at==size,"incomplete stock VP8 packet capture");
        if((settings.shape=="key")==bool(r.words[0]))rows.push_back(std::move(r));
    }
    require(rows.size()>1,"missing VP8 packet cohort");std::array<B,72> dst;std::array<W,8> values;
    auto call=[&](const Row &r,size_t n,size_t capacity){
        return fn(r.packet.data(),n,dst.data(),capacity,r.count,&values[0],&values[1],&values[2],&values[3],&values[4],&values[5],&values[6],&values[7]);
    };
    for(auto &r:rows){
        dst.fill(0xa5);values.fill(0xfeed);require(call(r,r.packet.size(),64)&&dst==r.expected&&values==r.words,"stock VP8 header or token partitions differ");
        dst.fill(0xa5);values.fill(0xfeed);auto before=dst;auto old=values;
        require(!call(r,r.packet.size(),r.words[7]-1)&&dst==before&&values==old,"short VP8 partition destination changed");
        require(!call(r,r.words[5]+r.words[6],64)&&dst==before&&values==old,"truncated VP8 partition changed outputs");
    }
    return measure(settings,[&](W i){auto &r=rows[(i+settings.seed)%rows.size()];
        require(call(r,r.packet.size(),64),"VP8 packet refused");return values[6]+dst[0];});
}
