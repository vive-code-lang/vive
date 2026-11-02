#include <algorithm>
#include <cstdint>
#include <span>
#include <vector>

using word = std::uint64_t;
struct Row { word key, id; };

extern "C" bool run_order_queries(word n, word mode, word *result) {
    std::vector<Row> data;
    data.reserve(n);
    for (word i = 0; i < n; ++i) {
        word key = mode == 0 ? i >> 2 : mode == 1 ? (n-i) >> 2 : ((i*2654435761) >> 8) & 31;
        data.push_back({key, i});
    }
    auto less = [](Row const& a, Row const& b) { return a.key < b.key; };
    word h = 7;
    for (word q = 0; q < 64; ++q) {
        word start = std::min(n/2, (q*7) & 31), trim = std::min(n/2, (q*11) & 31);
        auto s = std::span<const Row>(data).subspan(start, n-start-trim);
        if (mode == 0) {
            h = h*33 + (std::is_sorted_until(s.begin(), s.end(), less) - s.begin());
        } else if (mode == 1) {
            h = h*33 + std::is_sorted(s.begin(), s.end(), less);
        } else if (s.empty()) {
            h *= 1089;
        } else if (mode == 2) {
            auto [lo, hi] = std::minmax_element(s.begin(), s.end(), less);
            h = (h*33 + lo->id)*33 + hi->id;
        } else {
            auto lo = std::min_element(s.begin(), s.end(), less);
            auto hi = std::max_element(s.rbegin(), s.rend(), less);
            h = (h*33 + lo->id)*33 + hi->id;
        }
    }
    *result = h;
    return true;
}
