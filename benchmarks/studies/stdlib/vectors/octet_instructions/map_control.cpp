#include <cstddef>
#include <cstdint>
#include <limits>
#include <map>
#include <unordered_map>

struct WordHash {
    std::size_t operator()(std::uint8_t key) const noexcept {
        std::uint64_t h = (14695981039346656037ULL ^ key) * 1099511628211ULL;
        h = (h ^ (h >> 30)) * 13787848793156543929ULL;
        h = (h ^ (h >> 27)) * 10723151780598845931ULL;
        return h ^ (h >> 31);
    }
};

static void word(std::uint8_t *&out, std::uint64_t value) {
    for (unsigned shift = 0; shift < 64; shift += 8)
        *out++ = static_cast<std::uint8_t>(value >> shift);
}

template<class Map>
static std::uint64_t lookup(const Map &map, std::uint8_t key) {
    const auto entry = map.find(key);
    return entry == map.end() ? std::numeric_limits<std::uint64_t>::max() : entry->second;
}

extern "C" bool vive_octet_collections(const std::uint8_t *keys, std::size_t n,
                                       const std::uint8_t *queries, std::size_t count,
                                       std::uint8_t *frame, std::size_t, std::uint64_t *written) {
    std::unordered_map<std::uint8_t, std::uint64_t, WordHash> hashed;
    std::map<std::uint8_t, std::uint64_t> sorted;
    hashed.reserve(n);
    auto *out = frame;
    for (std::size_t i = 0; i < n; ++i) {
        *out++ = hashed.try_emplace(keys[i], i).second;
        *out++ = sorted.try_emplace(keys[i], i).second;
    }
    for (std::size_t i = 0; i < count; ++i) {
        word(out, lookup(hashed, queries[i]));
        word(out, lookup(sorted, queries[i]));
    }
    while (!sorted.empty()) {
        auto first = sorted.begin();
        *out++ = first->first;
        word(out, first->second);
        sorted.erase(first);
    }
    *written = out - frame;
    return true;
}
