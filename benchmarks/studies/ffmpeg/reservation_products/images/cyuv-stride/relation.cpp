#include <cstdint>
#include <algorithm>
using W=std::uint64_t; using Big=unsigned __int128;
static bool extent(W x,W w,W n,W p,W& end) {
    if (p>>63 || (n>1 && w>p)) return false;
    Big last=Big(n-1)*p+x+w;
    if (last>UINT64_MAX) return false;
    end=(W)last;return true;
}
extern "C" W relation(W a,W w,W n,W p,W b,W z,W m,W q) {
    W ae,be;
    if (!w||!z||!n||!m) return 0;
    if (!extent(a,w,n,p,ae)||!extent(b,z,m,q,be)) return 3;
    if (ae<=b||be<=a) return 0;
#ifdef LEAP
    if (p==q && p && w<=p && z<=q) {
        if (a>b) {std::swap(a,b);std::swap(w,z);std::swap(n,m);}
        W j=(b-a)/p; W start=a+j*p;
        if (start+w>b || (j+1<n && b+z>start+p)) return 2;
        return 1;
    }
#endif
    while (true) {
        if (a<=b) {
            if (a+w>b)return 2;
#ifdef LEAP
            W k=p?std::min((b-(a+w))/p,n-1):0;
            n-=k;a+=k*p;
#endif
            if (--n==0)return 1;
            a+=p;
        } else {
            if (b+z>a)return 2;
#ifdef LEAP
            W k=q?std::min((a-(b+z))/q,m-1):0;
            m-=k;b+=k*q;
#endif
            if (--m==0)return 1;
            b+=q;
        }
    }
}
