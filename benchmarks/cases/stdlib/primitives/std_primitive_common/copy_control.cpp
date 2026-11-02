#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <span>

struct Source { const std::uint8_t *data; std::size_t len; };
struct Destination { std::uint8_t *data; std::size_t len; };

extern "C" bool checked_body(const Source *src, const Destination *dst, std::uint64_t *count) {
    if (src->len > dst->len) return false;
    if (src->len) {
        std::span<const std::uint8_t> source(src->data, src->len);
        std::span<std::uint8_t> target(dst->data, dst->len);
        std::copy(source.begin(), source.end(), target.begin());
    }
    *count = src->len;
    return true;
}
