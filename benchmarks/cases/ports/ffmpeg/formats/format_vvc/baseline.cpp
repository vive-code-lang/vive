#include "packet_plan.hpp"
extern "C" bool cpp_format_vvc(const format::Byte *src,std::size_t n,format::Word width,
    format::Word extra,format::Word job,format::Word *status) {
    return format::packet_plan<true>(src,n,width,extra,job,status);
}
