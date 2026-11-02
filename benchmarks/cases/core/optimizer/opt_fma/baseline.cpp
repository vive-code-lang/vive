#include "view.hpp"
#include <array>
#include <cmath>
#include <cstring>

extern "C" bool opt_fma_environment();
namespace {
float load(const uint8_t *p) { float v; std::memcpy(&v,p,sizeof(v)); return v; }
constexpr std::array<unsigned,8> lane={2,0,3,5,1,4,7,6};
}

extern "C" bool cpp_opt_fma(const uint8_t *x,size_t nx,const uint8_t *y,size_t ny,
    uint8_t *s,size_t ns,uint64_t repeats,uint64_t start,uint64_t other,uint64_t groups,uint64_t *done) {
    if (!opt_fma_environment() || !opt::admitted(x,nx,done) || !opt::admitted(y,ny,done) ||
        !opt::admitted(s,ns,done) || !opt::disjoint(x,nx,s,ns) || !opt::disjoint(y,ny,s,ns)) return false;
    for(uint64_t pass=0;pass<repeats;++pass) {
        if (ns<32) return false;
        std::array<float,8> a;
        std::memcpy(a.data(),s,32);
        uint64_t i=start,j=other,count=groups;
        while(count && i<=nx && nx-i>=32 && j<=ny && ny-j>=32) {
            for(unsigned k=0;k<8;++k) a[lane[k]]=std::fma(load(x+i+4*k),load(y+j+4*k),a[lane[k]]);
            i+=32;j+=32;--count;
        }
        std::memcpy(s,a.data(),32);
        size_t pos=32;
        for(uint64_t v : {i,j,count}) {
            if (ns-pos<8) return false;
            std::memcpy(s+pos,&v,8);pos+=8;
        }
    }
    *done=repeats;return true;
}
