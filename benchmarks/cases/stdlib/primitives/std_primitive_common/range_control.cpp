#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <span>

struct View { std::uint8_t *data; std::size_t len; };

extern "C" bool move_body(const View *v, const std::uint64_t *s, const std::uint64_t *d,
                          const std::uint64_t *n, std::uint64_t *out) {
    if (*s > v->len || *n > v->len-*s || *d > v->len || *n > v->len-*d) return false;
    if (*n) std::memmove(v->data+*d,v->data+*s,*n);
    *out = *n;
    return true;
}
extern "C" bool fill_body(const View *v, const std::uint64_t *s, const std::uint64_t *n,
                          const std::uint64_t *byte, std::uint64_t *out) {
    if (*byte > 255 || *s > v->len || *n > v->len-*s) return false;
    if (*n) {
        auto region = std::span(v->data,v->len).subspan(*s,*n);
        std::fill(region.begin(),region.end(),static_cast<std::uint8_t>(*byte));
    }
    *out = *n;
    return true;
}
