#include "range_control.cpp"
#include "views.hpp"

extern "C" bool cpp_fill(std::uint8_t *data, std::size_t len, std::uint64_t a, std::uint64_t b,
                           std::uint64_t c, std::uint64_t *out) {
    if (!format::admit(format::write(data,len),format::out(out))) return false;
    View view{data,len};
    return fill_body(&view,&a,&b,&c,out);
}
