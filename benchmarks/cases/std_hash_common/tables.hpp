#pragma once
#include "items.hpp"
#include <unordered_set>
#include <type_traits>

namespace hash_bench {
using Word = std::uint64_t;

// Maps own their values. Sets own their keys, including the independent query
// used for removal. Keep both allocation lifetimes in the C++ control.
template<class T> T map_value(Word key) {
    if constexpr (std::is_same_v<T, Word>) return key ^ 90;
    else return Owner(key);
}
inline bool matches(Word value, Word key) { return value == (key ^ 90); }
inline bool matches(const Owner &value, Word key) {
    return value.size == 2 && value.data[0] == key && value.data[1] == (key ^ 90);
}

template<class T> struct MapTable : std::unordered_map<Word, T, Hash, Equal> {
    void put(Word key) { this->emplace(key, map_value<T>(key)); }
    void remove(Word key) { this->erase(key); }
    static std::pair<Word, bool> observe(const typename MapTable::value_type &entry) {
        return {entry.first, matches(entry.second, entry.first)};
    }
};

template<class T> struct SetTable : std::unordered_set<T, Hash, Equal> {
    void put(Word key) { this->emplace(key); }
    void remove(Word key) { this->erase(T(key)); }
    static std::pair<Word, bool> observe(const T &key) { return {tag(key), true}; }
};

template<class Table> Word capacity(const Table &table) {
    // These controls retain the standard max load factor of one.
    return table.bucket_count();
}
inline Word digest(std::initializer_list<Word> observations) {
    Word result = 7;
    for (Word value : observations) result = result * 33 + value;
    return result;
}
} // namespace hash_bench

#define HASH_TABLE_ENTRY(name, table) \
extern "C" bool name(std::uint64_t n, std::uint64_t mode, std::uint64_t *out) { \
    *out = run<table>(n, mode); \
    return true; \
}
