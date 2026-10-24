#include <cstddef>
#include <cstdint>
#include <span>

extern "C" std::size_t colang_scan(const std::uint8_t *data, std::size_t length) {
    std::span<const std::uint8_t> input(data, length);
    std::size_t frames = 0;
    while (!input.empty()) {
        const auto width = input.front();
        const auto tail = input.subspan(1);
        if (width > tail.size()) return ~(length - input.size());
        input = tail.subspan(width);
        ++frames;
    }
    return frames;
}
