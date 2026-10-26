#include <span>
#include <cstddef>
#include <cstdint>
extern "C" bool lookup(const std::uint64_t *p, std::size_t n, std::uint64_t *out) {
    std::span<const std::uint64_t> view(p, n);
    if (view.empty() || view[0] >= view.size()) return false;
    *out = view[view[0]];
    return true;
}
