#pragma once

#include <array>
#include <cstdint>
#include <functional>
#include <memory>
#include <unordered_map>
#include <unordered_set>

namespace lifecycle {
using Word = std::uint64_t;

struct Words {
    using Value = Word;
    using Hash = std::hash<Word>;
    using Equal = std::equal_to<Word>;
    static Value key(Word i) { return i; }
    static Value payload(Word i) { return i ^ 90; }
    static Word tag(Value v) { return v; }
    static bool matches(Value v, Word i) { return v == (i ^ 90); }
};

struct Owners {
    using Value = std::unique_ptr<std::array<Word, 2>>;
    struct Hash {
        std::size_t operator()(const Value &v) const {
            return std::hash<Word>{}((*v)[0]) ^ (std::hash<Word>{}((*v)[1]) << 1);
        }
    };
    struct Equal {
        bool operator()(const Value &a, const Value &b) const { return *a == *b; }
    };
    static Value key(Word i) {
        return std::make_unique<std::array<Word, 2>>(std::array<Word, 2>{i, i ^ 90});
    }
    static Value payload(Word i) { return key(i); }
    static Word tag(const Value &v) { return (*v)[0]; }
    static bool matches(const Value &v, Word i) { return (*v)[0] == i && (*v)[1] == (i ^ 90); }
};

template<class Item>
struct Map {
    using Table = std::unordered_map<Word, typename Item::Value>;
    using Entry = typename Table::value_type;
    static void put(Table &t, Word i) { t.emplace(i, Item::payload(i)); }
    static void remove(Table &t, Word i) { t.erase(i); }
    static Word tag(const Entry &e) { return e.first; }
    static bool valid(const Entry &e) { return Item::matches(e.second, e.first); }
};

template<class Item>
struct Set {
    using Table = std::unordered_set<typename Item::Value, typename Item::Hash, typename Item::Equal>;
    using Entry = typename Table::value_type;
    static void put(Table &t, Word i) { t.emplace(Item::key(i)); }
    static void remove(Table &t, Word i) { t.erase(Item::key(i)); }
    static Word tag(const Entry &e) { return Item::tag(e); }
    static bool valid(const Entry &) { return true; }
};
}
