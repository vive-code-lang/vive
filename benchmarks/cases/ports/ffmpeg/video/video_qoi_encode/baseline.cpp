#include "qoi.hpp"
using namespace video;
extern "C" bool cpp_video_qoi_encode(const byte*s,size_t n,byte*d,size_t cap,word w,word h,word*out){return qoi::encode(s,n,d,cap,w,h,out);}
