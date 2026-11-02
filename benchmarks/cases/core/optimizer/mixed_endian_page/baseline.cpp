#include <cstddef>
#include <cstdint>
#include <cstring>
struct Input { const std::uint8_t *data; std::size_t size; };
struct Output { std::uint8_t *data; std::size_t size; };
static bool fits(std::size_t length, std::uint64_t at, unsigned n) {
    return at <= length && n <= length - at;
}
extern "C" bool page_worker(Input src, Output dst, Output tags, std::uint64_t start,
                            std::uint64_t *output, std::uint64_t *marks, std::uint64_t limit, std::uint64_t cap) {
    for (;;) {
        if (!fits(src.size, start, 2)) return false;
        std::uint16_t tag;
        std::memcpy(&tag, src.data + start, 2);
        start += 2;
        if (!fits(dst.size, *output, 2)) return false;
        std::memcpy(dst.data + *output, &tag, 2);
        *output += 2;
        if (!fits(src.size, start, 4)) return false;
        std::uint32_t payload;
        std::memcpy(&payload, src.data + start, 4);
        start += 4;
        if (tag > cap || !fits(dst.size, *output, 4)) return false;
        payload = __builtin_bswap32(payload);
        std::memcpy(dst.data + *output, &payload, 4);
        *output += 4;
        if (*marks >= tags.size) return false;
        tags.data[(*marks)++] = static_cast<std::uint8_t>(tag);
        if (*output >= limit) return true;
    }
}
