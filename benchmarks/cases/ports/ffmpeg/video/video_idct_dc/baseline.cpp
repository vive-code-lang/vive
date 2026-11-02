#include "idct.hpp"
extern "C" bool cpp_video_idct_dc(video::byte *p, size_t n, video::byte *c, size_t m, video::word stride, video::word *out) {
    return video::idct<true>(p,n,c,m,stride,out);
}
