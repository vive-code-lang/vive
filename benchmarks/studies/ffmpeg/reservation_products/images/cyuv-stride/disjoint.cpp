#include <cstdint>
using W=std::uint64_t;
extern "C" W relation(W,W,W,W,W,W,W,W);
extern "C" bool vive_cyuv_disjoint(W a,W w,W p,W b,W z,W q,W n){return relation(a,w,n,p,b,z,n,q)<2;}
