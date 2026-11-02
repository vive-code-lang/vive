// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <array>
#include <vector>
using B=std::uint8_t; using W=std::uint64_t;
using Fn=bool (*)(const B*,size_t,B*,size_t,B*,size_t,W,W,W,W,W,W*);
struct Shape {std::string_view name; int bits, side, fx, fy;};
static constexpr Shape shapes[] = {{"integer8",8,16,0,0}, {"axis8",8,16,2,0}, {"corner8",8,8,3,3}, {"diagonal8",8,16,2,2}, {"vertical10",10,8,0,2}, {"diagonal10",10,8,2,2}};
struct Block { const B *src; size_t n; int stride; };
bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    const auto fn=reinterpret_cast<Fn>(symbol);
    const auto found=std::find_if(std::begin(shapes),std::end(shapes),[&](auto s){return s.name==settings.shape;});
    require(found!=std::end(shapes),"unknown luma shape");
    const int depth=found->bits, side=found->side, fx=found->fx, fy=found->fy;
    constexpr int pitch=128;
    const int u=depth>8?2:1, cols=side+(fx?5:0), rows=side+(fy?5:0), mask=(1<<depth)-1;
    std::array<B,128*96> plane{};
    std::uint32_t state=264;
    for(size_t i=0;i<plane.size();i+=u) {
        state^=state<<13;state^=state>>17;state^=state<<5;
        int p=state&mask;plane[i]=p;if(u==2)plane[i+1]=p>>8;
    }
    std::vector<Block> blocks;
    const size_t bytes=side*side*u;
    std::vector<B> dst(bytes+8), temp(4*side*(side+5)+8);
    constexpr int weight[]={1,-5,20,20,-5,1};
    for(int origin:{32*pitch+16*u,34*pitch+32*u,36*pitch+16*u,38*pitch+32*u}) for(int sign:{1,-1}){
        int stride=sign*pitch;
        auto sample=[&](int x,int y){auto *p=plane.data()+origin+y*stride+x*u;return int(p[0])+(u==2?256*p[1]:0);};
        auto dot=[&](int x,int y,int dx,int dy){int sum=0;for(int k=0;k<6;++k)sum+=weight[k]*sample(x+dx*(k-2),y+dy*(k-2));return sum;};
        auto grid=[&](int hx,int hy){
            int x=hx/2,y=hy/2;
            if(!(hx%2 || hy%2))return sample(x,y);
            if(hx%2 && hy%2){int v=0;for(int k=0;k<6;++k)v+=weight[k]*dot(x,y+k-2,1,0);return std::clamp((v+512)>>10,0,mask);}
            return std::clamp((dot(x,y,hx%2,hy%2)+16)>>5,0,mask);
        };
        std::vector<B> expected(dst.size(),0xa5), scratch(temp.size(),0xa5);
        for(int y=0;y<side;++y)for(int x=0;x<side;++x){
            int hx=2*x+fx/2,hy=2*y+fy/2,a,b;
            if(fx%2 && fy%2){a=grid(2*x+1,2*y+2*(fy==3));b=grid(2*x+2*(fx==3),2*y+1);}
            else {a=grid(hx,hy);b=grid(hx+fx%2,hy+fy%2);}
            const int v=(a+b+1)/2;expected[u*(side*y+x)]=v;if(u==2)expected[u*(side*y+x)+1]=v>>8;
        }
        if(fx && fy && (fx==2||fy==2)) for(int y=-2;y<side+3;++y)for(int x=0;x<side;++x){
            std::uint32_t v=dot(x,y,1,0);for(int k=0;k<4;++k)scratch[4*((y+2)*side+x)+k]=v>>(8*k);
        }
        const int top=fy?2:0,left=fx?2:0;
        Block b{plane.data()+origin-(sign>0?top:rows-1-top)*pitch-left*u,
                size_t((rows-1)*pitch+cols*u),stride};
        blocks.push_back(b);
        std::fill(dst.begin(),dst.end(),0xa5);std::fill(temp.begin(),temp.end(),0xa5);W out=0xfeed;
        require(fn(b.src,b.n,dst.data(),bytes,temp.data(),temp.size()-8,b.stride,depth,side,fx,fy,&out)
                && out==W(side*side) && dst==expected && temp==scratch,"luma samples or intermediate sums differ");
        out=0xfeed;
        require(!fn(b.src,b.n,dst.data(),bytes-1,temp.data(),temp.size()-8,b.stride,depth,side,fx,fy,&out)
                && out==0xfeed && dst==expected && temp==scratch,"short luma target changed state");
    }
    return measure(settings,[&](W i){auto b=blocks[(i+settings.seed)%blocks.size()];W count;
        require(fn(b.src,b.n,dst.data(),bytes,temp.data(),temp.size()-8,b.stride,depth,side,fx,fy,&count),"luma refused");
        return count+dst[i%bytes];});
}
