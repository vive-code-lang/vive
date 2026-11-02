// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <algorithm>
#include <cstdint>
using W=std::uint64_t;using Big=unsigned __int128;
struct Grid {W first,width,rows,pitch;};
static bool extent(const Grid& g,W& end) {
    if(g.pitch>>63 || (g.rows>1 && g.width>g.pitch))return false;
    Big finish=Big(g.first)+Big(g.rows-1)*g.pitch+g.width;
    if(finish>UINT64_MAX)return false;
    end=(W)finish;return true;
}
// The first grid contains exactly one interval, or is the dense grid of an
// integer-pitch ratio. Its starts have a fixed phase relative to every row
// of the sparse grid. Compare adjacent candidates at the first eligible row.
static bool commensurate(Grid a,Grid b) {
    W j=0;
    if(b.first+b.width<=a.first) {
        if(b.rows==1)return false;
        j=(a.first-(b.first+b.width))/b.pitch+1;
        if(j>=b.rows)return false;
    }
    W x=b.first+j*b.pitch, stop=x+b.width;
    if(a.rows==1)return a.first<stop && x<a.first+a.width;
    W i=x<a.first?0:std::min((x-a.first)/a.pitch,a.rows-1);
    W lo=a.first+i*a.pitch;
    if(lo<stop && x<lo+a.width)return true;
    return i+1<a.rows && lo+a.pitch<stop;
}
extern "C" W relation(W a,W w,W n,W p,W b,W z,W m,W q) {
    if(!w||!z||!n||!m)return 0;
    Grid x{a,w,n,p},y{b,z,m,q};W ex,ey;
    if(!extent(x,ex)||!extent(y,ey))return 3;
    if(ex<=b||ey<=a)return 0;
    if(n==1 || m==1){
        if(m==1)std::swap(x,y);
        return commensurate(x,y)?2:1;
    }
    if(p>q)std::swap(x,y);
    if(y.pitch%x.pitch==0)return commensurate(x,y)?2:1;
    for(;;) {
        if(a<=b){
            if(a+w>b)return 2;
            if(--n==0)return 1;
            a+=p;
        } else {
            if(b+z>a)return 2;
            if(--m==0)return 1;
            b+=q;
        }
    }
}
