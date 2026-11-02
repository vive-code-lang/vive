#include "bench.hpp"
#include <array>
#include <vector>
using B=std::uint8_t;using W=std::uint64_t;using Fn=bool(*)(const B*,size_t,B*,size_t,W,W,W,W,W,W,W,W,W,W*);
bench::Sample bench::exercise(void *ptr,const Settings&s){auto fn=reinterpret_cast<Fn>(ptr);int depth=s.shape=="field10"?10:8;
    int u=depth>8?2:1,w=8,h=depth==10?4:8,pitch=depth==10?128:64;bool integer=s.shape=="integer8";
    std::array<B,2048> src{},dst;std::uint32_t state=264;
    for(size_t i=0;i<src.size();i+=u){state^=state<<13;state^=state>>17;state^=state<<5;int v=state&((1<<depth)-1);src[i]=v;if(u==2)src[i+1]=v>>8;}
    auto sample=[&](const auto&a,int i){return int(a[i])+(u==2?256*a[i+1]:0);};
    struct Case{int x,y,sign,at;};std::vector<Case> cases;
    for(int sign:{1,-1})for(int phase=integer?0:1;phase<(integer?1:64);++phase){
        int x=phase%8,y=phase/8,at=sign>0?8:8+pitch*8;Case c{x,y,sign,at};cases.push_back(c);
        for(int avg:{0,1}){dst.fill(93);auto expected=dst;
            for(int r=0;r<h;++r)for(int col=0;col<w;++col){int i=at+r*sign*pitch+col*u,sum=0;
                for(int dy=0;dy<2;++dy)for(int dx=0;dx<2;++dx){int weight=(dx?x:8-x)*(dy?y:8-y);
                    if(weight)sum+=weight*sample(src,i+dy*sign*pitch+dx*u);}
                int v=(sum+32)/64;if(avg)v=(v+sample(dst,i)+1)/2;expected[i]=v;if(u==2)expected[i+1]=v>>8;
            }
            W out=0xfeed;require(fn(src.data(),src.size(),dst.data(),dst.size(),at,at,sign*pitch,depth,w,h,x,y,avg,&out)&&out==W(w*h)&&dst==expected,"chroma pixels/guards differ");
            out=0xfeed;require(!fn(src.data(),src.size(),dst.data(),at+w*u-1,at,at,sign*pitch,depth,w,h,x,y,avg,&out)&&out==0xfeed&&dst==expected,"short chroma output changed state");
        }
    }
    return measure(s,[&](W i){auto c=cases[(s.seed+i/2)%cases.size()];W n;require(fn(src.data(),src.size(),dst.data(),dst.size(),c.at,c.at,c.sign*pitch,depth,w,h,c.x,c.y,i&1,&n),"chroma refused");return n+dst[c.at];});}
