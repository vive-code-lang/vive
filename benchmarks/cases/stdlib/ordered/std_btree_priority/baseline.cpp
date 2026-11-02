#include <cstdint>
#include <tuple>

extern "C" bool cpp_std_btree_priority(std::uint64_t x, std::uint64_t y, std::uint64_t z,
                                      std::uint64_t w, std::uint64_t *result) {
    const auto left = std::tie(x, z), right = std::tie(y, w);
    const std::uint64_t order = left < right ? 0 : right < left ? 2 : 1;
    *result = (order * 33 + z) * 33 + (w + 1);
    return true;
}
