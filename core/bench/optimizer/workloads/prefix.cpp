#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <span>

extern "C" bool prefix_digest(std::uint64_t *data, std::size_t len, std::uint64_t *out) {
    auto words = std::span(data, len);
    if (words.empty()) return false;
    const auto count = words[0];
    auto slots = words.subspan(1).first(std::min<std::size_t>(count, len - 1));
    std::uint64_t prefix = 0;
    for (auto &slot : slots) {
        prefix += slot;
        slot = prefix;
    }
    if (slots.size() != count) return false;
    std::uint64_t result = 0;
    for (auto it = slots.rbegin(); it != slots.rend(); ++it) {
        result = result * 33 ^ *it;
    }
    *out = result;
    return true;
}
