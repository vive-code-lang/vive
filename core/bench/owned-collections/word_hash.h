#pragma once

#include <cstdint>

struct OwnerHash {
    template<class Key> std::uint64_t operator()(const Key& key) const {
        std::uint64_t h = (14695981039346656037ull ^ key.size()) * 1099511628211ull;
        for (auto word : key) h = (h ^ word) * 1099511628211ull;
        h = (h ^ (h >> 30)) * 13787848793156543929ull;
        h = (h ^ (h >> 27)) * 10723151780598845931ull;
        return h ^ (h >> 31);
    }
};
