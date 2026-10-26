#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <memory>

extern "C" bool holdout_allocations_denied;

extern "C" bool cpp_compact(const std::uint64_t *words, std::size_t len, std::uint64_t *out) {
    if (!out || !words || !len || holdout_allocations_denied) return false;
    auto *cells = static_cast<std::uint64_t *>(std::calloc(len, sizeof *words));
    if (!cells) return false;
    std::unique_ptr<std::uint64_t, decltype(&std::free)> copy(cells, std::free);
    std::memcpy(cells, words, len * sizeof *words);
    auto count = cells[0];
    if (count > len - 1) return false;
    auto *first = cells + 1;
    auto *last = std::unique(first, first + count);
    std::uint64_t digest = last - first;
    while (last != first) digest = (digest * 33) ^ *--last;
    *out = digest;
    return true;
}
