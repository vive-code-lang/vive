#include "items.hpp"
#include <vector>
using Word = std::uint64_t;

extern "C" bool disjoint(Word n, Word reverse, Word width, Word code, Word *out) {
    std::unordered_map<Owner, Owner, Hash, Equal> map;
    map.reserve(n);
    for (Word i = 0; i < n; ++i) {
        Word rank = reverse ? n - 1 - i : i;
        map.emplace(Owner(rank + 100), Owner(rank + 700));
    }
    std::vector<Owner> queries;
    queries.reserve(width);
    for (Word i = 0; i < width; ++i) queries.emplace_back(100 + ((code >> (4 * i)) & 15));

    std::vector<Owner *> residents;
    residents.reserve(width);
    Word projection = 256;
    for (const auto &query : queries) {
        auto found = map.find(query);
        auto value = found == map.end() ? nullptr : &found->second;
        if (value && std::find(residents.begin(), residents.end(), value) != residents.end()) {
            projection = 0;
            break;
        }
        residents.push_back(value);
    }
    queries.clear();
    if (projection) {
        for (Word i = 0; i < width; ++i) {
            if (!residents[i]) continue;
            if (tag(*residents[i]) != 700 + ((code >> (4 * i)) & 15)) return false;
            projection |= Word{1} << i;
        }
    }
    for (const auto &[key, value] : map)
        if (tag(value) != tag(key) + 600) return false;
    *out = projection;
    return true;
}
