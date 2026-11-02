#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstring>
struct Input { const std::uint8_t *data; std::size_t size; };
struct Output { std::uint8_t *data; std::size_t size; };
static std::size_t left(std::size_t len, std::uint64_t start) { return start < len ? len - start : 0; }
extern "C" bool page_worker(Input src, Output dst, Output tags, std::uint64_t start,
                            std::uint64_t *output, std::uint64_t *marks, std::uint64_t limit, std::uint64_t cap) {
    auto out = *output, mark = *marks;
    const auto records = limit > out ? 1 + (limit - 1 - out) / 6 : 1;
    const auto full = std::min({records, left(src.size, start) / 6, left(dst.size, out) / 6, left(tags.size, mark)});
    for (std::uint64_t i = 0; i < full; ++i) {
        std::uint16_t tag;
        std::uint32_t payload;
        std::memcpy(&tag, src.data + start, 2);
        std::memcpy(dst.data + out, &tag, 2);
        out += 2;
        if (tag > cap) { *output = out; *marks = mark; return false; }
        std::memcpy(&payload, src.data + start + 2, 4);
        payload = __builtin_bswap32(payload);
        std::memcpy(dst.data + out, &payload, 4);
        out += 4;
        tags.data[mark++] = static_cast<std::uint8_t>(tag);
        start += 6;
    }
    *output = out; *marks = mark;
    if (full == records) return true;
    // A short final record may still write its first field or its payload.
    if (left(src.size, start) < 2) return false;
    std::uint16_t tag;
    std::memcpy(&tag, src.data + start, 2);
    if (left(dst.size, out) < 2) return false;
    std::memcpy(dst.data + out, &tag, 2);
    *output += 2;
    if (left(src.size, start + 2) < 4 || tag > cap || left(dst.size, *output) < 4) return false;
    std::uint32_t payload;
    std::memcpy(&payload, src.data + start + 2, 4);
    payload = __builtin_bswap32(payload);
    std::memcpy(dst.data + *output, &payload, 4);
    *output += 4;
    return false;
}
