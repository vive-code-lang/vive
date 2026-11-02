#include <algorithm>
#include <cstdint>
#include <span>
#include <vector>

extern "C" bool run_ring_walk(std::uint64_t cap, std::uint64_t queries, std::uint64_t *result) {
    std::vector<std::uint64_t> storage;
    storage.reserve(cap);
    for (std::uint64_t i = 0; i < cap; ++i) storage.push_back(i * 2654435761 + 109);
    std::span<const std::uint64_t> data(storage);
    std::uint64_t pos = 0, h = 7, seed = 11;
    for (std::uint64_t i = 0; i < queries; ++i) {
        seed = seed * 1664525 + 1013904223;
        auto n = std::min((seed >> 16) & 31, cap);
        auto first = std::min(n, cap - pos);
        h = h * 33 + first;
        for (auto value : data.subspan(pos, first)) h = h * 33 + value;
        for (auto value : data.first(n - first)) h = h * 33 + value;
        auto accepted = (i & 7) == 0 ? n / 2 : n;
        auto room = cap - pos;
        pos = accepted < room ? pos + accepted : accepted - room;
    }
    *result = h * 33 + pos;
    return true;
}
