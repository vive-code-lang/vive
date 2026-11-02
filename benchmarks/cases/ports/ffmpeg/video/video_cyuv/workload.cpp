#include "bench.hpp"
#include <fstream>
#include <vector>
using B=std::uint8_t;using W=std::uint64_t;using Fn=bool(*)(const B*,size_t,B*,size_t,B*,size_t,B*,size_t,W,W,W,W,W);
bench::Sample bench::exercise(void *ptr,const Settings&s){auto fn=reinterpret_cast<Fn>(ptr);int w=s.shape=="aura"?160:176, raw=s.shape=="raw", aura=s.shape=="aura";constexpr int h=4;
    struct Packet{std::vector<B> src,answer;};std::vector<Packet> corpus;
    std::ifstream file("cyuv-cases.bin",std::ios::binary);require(file.good(),"CYUV fixtures missing");
    for(int k=0;k<3;++k){int width=k==1?160:176;int packed=k==2;size_t n=packed?width*h*2:48+h*width/4*3;
        for(int j=0;j<8;++j){Packet p;p.src.resize(n);p.answer.resize(width*h*(packed?4:3)/2);
            file.read(reinterpret_cast<char*>(p.src.data()),p.src.size());file.read(reinterpret_cast<char*>(p.answer.data()),p.answer.size());require(file.good(),"truncated CYUV fixtures");
            if(k==(raw?2:aura?1:0))corpus.push_back(std::move(p));}}
    size_t yn=raw?2*w:w,cn=raw?0:w/4;std::vector<B> y(yn+1,0xa5),u(cn+1,0xa5),v(cn+1,0xa5);
    auto call=[&](const Packet&p,int row,size_t n){return fn(p.src.data(),n,y.data(),yn,u.data(),cn,v.data(),cn,w,h,row,raw,aura);};
    for(auto &p:corpus)for(int row=0;row<h;++row){require(call(p,row,p.src.size()),"CYUV row refused");
        require(std::equal(y.begin(),y.end()-1,p.answer.begin()+row*yn) && std::equal(u.begin(),u.end()-1,p.answer.begin()+h*yn+row*cn)
            && std::equal(v.begin(),v.end()-1,p.answer.begin()+h*yn+h*cn+row*cn) && y.back()==0xa5 && u.back()==0xa5 && v.back()==0xa5,"CYUV output differs");
        const auto oldy=y,oldu=u,oldv=v;require(!call(p,row,1)&&y==oldy&&u==oldu&&v==oldv,"short CYUV packet changed output");}
    return measure(s,[&](W i){auto j=i+s.seed;require(call(corpus[(j/h)%corpus.size()],j%h,corpus[(j/h)%corpus.size()].src.size()),"CYUV row refused");return W(y[i%yn]);});}
