#include <cstddef>
#include <cstdint>
#include <cstring>

extern "C" bool vive_wv_file_packet_prefix(const std::uint8_t *header, std::size_t length,
                                          std::uint8_t *destination, std::size_t capacity,
                                          std::uint64_t payload) {
    if (length != 32 || capacity < 32 || payload > capacity - 32 || !header || !destination)
        return false;
    auto src = reinterpret_cast<std::uintptr_t>(header);
    auto dst = reinterpret_cast<std::uintptr_t>(destination);
    if (UINTPTR_MAX - src < 31 || UINTPTR_MAX - dst < capacity - 1 ||
        (src <= dst + (capacity - 1) && dst <= src + 31))
        return false;
    std::memcpy(destination, header, 32);
    return true;
}
