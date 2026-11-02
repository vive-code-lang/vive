#include "valid_utf8.hpp"
#include "search_control.cpp"

extern "C" bool cpp_text_search(const std::uint8_t *raw, std::size_t n, const std::uint8_t *pat,
                                std::size_t m, std::uint8_t *out, std::size_t cap, std::uint64_t a,
                                std::uint64_t b, std::uint64_t c, std::uint64_t d, std::uint64_t op,
                                std::uint64_t *sample) {
    if (!valid_utf8(raw,n) || !valid_utf8(pat,m)) return false;
    return cpp_search(reinterpret_cast<const char *>(raw),n,reinterpret_cast<const char *>(pat),m,
                      out,cap,a,b,c,d,op,sample);
}
