#include <cstdint>
#include <new>
#include <unordered_set>

extern "C" __attribute__((noinline)) bool vive_set_series(std::uint64_t n,
        std::uint64_t salt, std::uint64_t spare, std::uint64_t *out) {
    try {
        std::unordered_set<std::uint64_t> table;
        if (spare) table.reserve(spare);
        for (std::uint64_t i = 0; i < n; ++i) {
            auto key = i + salt;
            table.emplace(key);
        }
        std::uint64_t digest = 7;
        for (std::uint64_t i = 0; i < n; ++i) {
            auto found = table.find(i + salt);
            if (found == table.end()) return false;
            digest = digest * 33 + (*found ^ 90);
        }
        *out = digest;
        return true;
    } catch (const std::bad_alloc&) {
        return false;
    }
}
