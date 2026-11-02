#include "edge_control.cpp"
#include "valid_utf8.hpp"
#include <vector>

extern "C" bool cpp_text_edges(const std::uint8_t *raw, std::size_t n, const std::uint8_t *pat,
                               std::size_t m, std::uint8_t *out, std::size_t cap,
                               std::uint64_t a, std::uint64_t b, std::uint64_t c, std::uint64_t d,
                               std::uint64_t op, std::uint64_t *sample) {
    if (!valid_utf8(raw,n) || !valid_utf8(pat,m)) return false;
    if (op != 4)
        return cpp_edges(reinterpret_cast<const char *>(raw),n,reinterpret_cast<const char *>(pat),m,
                         out,cap,a,b,c,d,op,sample);
    std::vector<std::uint8_t> text(raw,raw+n);
    text_meter(1,0);
    std::vector<std::uint8_t> tail(text.begin()+a,text.end());
    text.resize(a);
    *sample = ((text.size()*257+text.capacity())*257+tail.size())*257+tail.capacity();
    text_meter(0,*sample);
    std::copy(text.begin(),text.end(),out);
    std::copy(tail.begin(),tail.end(),out+text.size());
    return true;
}
