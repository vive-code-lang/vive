#include <bit>
#include <cassert>
#include <cstdint>
#include <memory>
#include <unordered_map>
#include <unordered_set>

using Word = std::uint64_t;

struct Salt {
    Word seed;
    Word factor = 1099511628211ULL;
};

template<bool Collide>
struct Hasher {
    std::shared_ptr<const Salt> salt;

    std::size_t operator()(Word key) const noexcept {
        if constexpr (Collide) return 31;
        Word digest = salt->seed;
        for (unsigned i = 0; i < sizeof(key); ++i) {
            digest = std::rotl(digest ^ (key & 255), 9) * salt->factor;
            key >>= 8;
        }
        return digest;
    }
};

template<bool Collide>
Word map_history(Word n, Word seed, Word cap, bool reserve) {
    const auto salt = std::make_shared<Salt>(Salt{seed});
    std::unordered_map<Word, std::unique_ptr<Word>, Hasher<Collide>> map(0, Hasher<Collide>{salt});
    if (reserve && cap) map.reserve(cap);
    Word h = 7;
    for (Word i = 0; i < n; ++i) {
        Word key = 31 * i + 7;
        auto initial = std::make_unique<Word>(i + 100);
        bool inserted = map.try_emplace(key, std::move(initial)).second;
        assert(inserted);
        auto offered = std::make_unique<Word>(i + 200);
        bool duplicate = !map.try_emplace(key, std::move(offered)).second;
        assert(duplicate);
        h = h * 33 + *offered;
    }
    // Vive and Rust reserve additional entries. C++ reserve takes a total.
    map.reserve(map.size() + n + 37);
    for (Word i = 0; i < n; ++i) {
        Word key = 31 * i + 7;
        h = h * 33 + *map.at(key);
        auto removed = map.extract(key);
        h = h * 33 + *removed.mapped();
    }
    auto hasher = map.hash_function();
    assert(hasher.salt.get() == salt.get());
    return h * 33 + hasher(23);
}

template<bool Collide>
Word set_history(Word n, Word seed, Word cap, bool reserve) {
    const auto salt = std::make_shared<Salt>(Salt{seed});
    std::unordered_set<Word, Hasher<Collide>> set(0, Hasher<Collide>{salt});
    if (reserve && cap) set.reserve(cap);
    Word h = 7;
    for (Word i = 0; i < n; ++i) {
        Word key = 31 * i + 7;
        bool inserted = set.insert(key).second;
        bool duplicate = !set.insert(key).second;
        assert(inserted && duplicate);
    }
    set.reserve(set.size() + n + 37);
    for (Word i = 0; i < n; ++i) {
        Word key = 31 * i + 7;
        h = h * 33 + *set.find(key);
        auto removed = set.extract(key);
        h = h * 33 + removed.value();
    }
    auto hasher = set.hash_function();
    assert(hasher.salt.get() == salt.get());
    return h * 33 + hasher(23);
}

extern "C" bool stock_history(Word mode, Word n, Word seed, std::size_t cap, Word reserve, Word *out) {
    switch (mode) {
    case 0: *out = map_history<false>(n, seed, cap, reserve); break;
    case 1: *out = map_history<true>(n, seed, cap, reserve); break;
    case 2: *out = set_history<false>(n, seed, cap, reserve); break;
    case 3: *out = set_history<true>(n, seed, cap, reserve); break;
    default: return false;
    }
    return true;
}
