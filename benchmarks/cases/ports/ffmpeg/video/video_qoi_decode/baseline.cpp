#include "qoi.hpp"
using namespace video;
extern "C" bool cpp_video_qoi_decode(const byte*s,size_t n,byte*d,size_t cap,word*out){return qoi::decode(s,n,d,cap,out);}
