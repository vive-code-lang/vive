#include <cstddef>
#include <cstdint>
#include <cstring>
#include <string>

extern "C" bool text_meter(std::uint64_t, std::uint64_t);

extern "C" bool vive_mutation(const std::uint8_t *raw, std::size_t n, std::uint8_t *out,
                              std::size_t room, std::uint64_t capacity, std::uint64_t prefix,
                              std::uint64_t first, std::uint64_t stop, std::uint64_t op,
                              std::uint64_t, std::uint64_t *result) {
    std::string source(reinterpret_cast<const char *>(raw), n);
    std::string dest;
    dest.reserve(capacity);
    dest.append(prefix, 'A');
    if (op != 0 || first > stop || stop > n || prefix+stop-first > room) return false;
    const char *src = source.data();
    const std::uintptr_t old = reinterpret_cast<std::uintptr_t>(dest.data());
    const bool needs_growth = prefix+stop-first > dest.capacity();
    text_meter(1, 0);
    dest.append(src+first, stop-first);
    const std::uint64_t sample = 33*dest.size()+dest.capacity();
    text_meter(0, sample);
    if ((old != reinterpret_cast<std::uintptr_t>(dest.data())) != needs_growth ||
        src != source.data() || src == dest.data() || std::memcmp(src, raw, n) != 0) return false;
    std::memcpy(out, dest.data(), dest.size());
    *result = sample;
    return true;
}
