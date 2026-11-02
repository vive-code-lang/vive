#include "copy_control.cpp"
#include "views.hpp"

extern "C" bool cpp_copy(const std::uint8_t *p, std::size_t n, std::uint8_t *q, std::size_t cap,
                         std::uint64_t *out) {
    if (!format::admit(format::read(p,n),format::write(q,cap),format::out(out))) return false;
    Source src{p,n}; Destination dst{q,cap};
    return checked_body(&src,&dst,out);
}
