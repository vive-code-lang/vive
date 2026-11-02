#include "packet_plan.hpp"
extern "C" bool cpp_format_hevc(const format::Byte *src,std::size_t n,format::Word width,
    format::Word extra,format::Word job,format::Word *status) {
    return format::packet_plan<false>(src,n,width,extra,job,status);
}
