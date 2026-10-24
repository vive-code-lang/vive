#include <cstddef>
#include <cstdint>
#include <span>

extern "C" std::uint32_t colang_index(const std::uint8_t *__restrict src, std::size_t n,
    std::size_t *__restrict offsets, std::size_t capacity,
    std::size_t *__restrict written, std::size_t *__restrict offset) {
    std::span<const std::uint8_t> input(src, n);
    std::span<std::size_t> output(offsets, capacity);
    std::uint32_t status = 0;
    while (!input.empty()) {
        const auto width = input.front();
        const auto tail = input.subspan(1);
        if (width > tail.size()) {
            status = 1;
            break;
        }
        if (output.empty()) {
            status = 2;
            break;
        }
        output.front() = n - input.size();
        output = output.subspan(1);
        input = tail.subspan(width);
    }
    *written = capacity - output.size();
    *offset = n - input.size();
    return status;
}
