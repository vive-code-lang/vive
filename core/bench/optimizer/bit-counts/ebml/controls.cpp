#include <bit>
#include <cstdint>

extern "C" bool vive_entry(std::uint64_t value, std::uint64_t *out) {
    *out = std::bit_cast<std::uint64_t>(static_cast<double>(value));
    return true;
}
