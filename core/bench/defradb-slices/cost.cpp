#include <cstddef>
#include <cstdint>
#include <span>

extern "C" void cpp_update(std::uint64_t *data, std::size_t len) {
    auto slots = std::span(data, len);
    for (std::size_t i = 0; i < slots.size(); ++i) {
        slots[i] += (UINT64_C(0x9e3779b97f4a7c15) ^ i);
    }
}
