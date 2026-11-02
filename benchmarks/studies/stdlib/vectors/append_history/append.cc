#include <cstddef>
#include <cstdint>
#include <cstring>
#include <string>
#include <string_view>

extern "C" bool text_meter(std::uint64_t active, std::uint64_t sample);
extern "C" {
std::size_t cpp_initial_capacity, cpp_final_capacity;
}

extern "C" bool cpp_append(const std::uint8_t *raw, std::size_t n, std::uint8_t *out,
                           std::size_t, std::uint64_t cap, std::uint64_t prefix,
                           std::uint64_t first, std::uint64_t stop, std::uint64_t,
                           std::uint64_t, std::uint64_t *result) {
    std::string text;
    text.reserve(cap);
    text.append(prefix, 'A');
    const std::string source(reinterpret_cast<const char *>(raw), n);
    const auto part = std::string_view(source).substr(first, stop - first);
    cpp_initial_capacity = text.capacity();
    text_meter(1, 0);
    text.append(part);
    const std::uint64_t sample = text.size() * 33 + text.capacity();
    text_meter(0, sample);
    cpp_final_capacity = text.capacity();
    std::memcpy(out, text.data(), text.size());
    *result = sample;
    return true;
}
