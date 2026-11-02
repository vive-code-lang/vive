#include "bench.hpp"
#include <array>
#include <vector>
using B=std::uint8_t;using W=std::uint64_t;using Fn=bool(*)(const B*,size_t,B*,size_t,W,W,W,W,W,W,W,W,W,W,W*);
bench::Sample bench::exercise(void *ptr,const Settings&s){auto fn=reinterpret_cast<Fn>(ptr);
    size_t w=s.shape=="rgba-tile"?1280:321,h=w==1280?720:183,u=s.shape=="u8-edge"?1:s.shape=="rgba-tile"?4:s.shape=="rgb48-tile"?6:3;
    size_t slice=s.shape.find("edge")!=std::string::npos?17:8, sp=(w*u+63)/64*64,dp=(h*u+63)/64*64;
    std::vector<B> src(sp*h),dst(dp*slice+8);
    for(size_t y=0;y<h;++y)for(size_t x=0;x<w*u;++x)src[y*sp+x]=x*43+y*71+(x*y>>1)+107;
    struct Case{size_t start,dir,sn,dn;};std::vector<Case> cases;
    for(size_t start:{size_t(0),w-slice})for(size_t dir:{size_t(1),size_t(2)})for(size_t neg:{size_t(0),size_t(1)}){
        Case c{start,dir,neg,1-neg};cases.push_back(c);std::fill(dst.begin(),dst.end(),0xa5);auto want=dst;
        for(size_t r=0;r<h;++r)for(size_t col=0;col<w;++col){auto outrow=(dir&2)?w-1-col:col;if(outrow<start||outrow>=start+slice)continue;
            size_t dr=c.dn?slice-1-(outrow-start):outrow-start,dc=(dir&1)?h-1-r:r,sr=c.sn?h-1-r:r;
            for(size_t j=0;j<u;++j)want[dr*dp+dc*u+j]=src[sr*sp+col*u+j];}
        W n=0xfeed;require(fn(src.data(),src.size(),dst.data(),dst.size()-8,w,h,start,start+slice,u,sp,dp,c.sn,c.dn,dir,&n)&&n==h*slice*u&&dst==want,"transpose slice differs");
        n=0xfeed;require(!fn(src.data(),src.size(),dst.data(),(slice-1)*dp+h*u-1,w,h,start,start+slice,u,sp,dp,c.sn,c.dn,dir,&n)&&n==0xfeed&&dst==want,"short transpose slice changed state");
    }
    return measure(s,[&](W i){auto c=cases[(s.seed+i)%cases.size()];W n;require(fn(src.data(),src.size(),dst.data(),dst.size()-8,w,h,c.start,c.start+slice,u,sp,dp,c.sn,c.dn,c.dir,&n),"transpose refused");return n+dst[i%(h*u)];});}
