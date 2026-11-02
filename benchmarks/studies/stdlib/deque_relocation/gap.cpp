#include <algorithm>
#include <cstdint>
#include <optional>
#include <vector>

extern "C" bool run_gap_loop(std::uint64_t iterations, std::uint64_t growth, std::uint64_t *out) {
    std::vector<std::optional<std::uint64_t>> cells(16);
    cells[0] = 41;
    std::uint64_t state = 19, result = 0;
    for (std::uint64_t i = 0; i < iterations; ++i) {
        state = state * 1664525 + 1013904223;
        auto count = (state >> 9) & 15, cut = state & 31;
        const auto old = cells.size();
        if (growth && !(i & 255)) { count = old + 1; cut = 0; }
        const bool accepted = cut <= old;
        if (accepted && count > old) {
            cells.resize(count);
            std::move_backward(cells.begin() + cut, cells.begin() + old, cells.end());
            std::fill_n(cells.begin() + cut, count - old, std::nullopt);
        }
        result = result * 33 + accepted;
    }
    result = result * 33 + cells.size();
    for (std::size_t i = 0; i < cells.size(); ++i)
        if (cells[i]) result = result * 33 + i + *cells[i];
    *out = result;
    return true;
}
