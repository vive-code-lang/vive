#include <bit>
#include <cstdint>
#include <unordered_map>
using Word = std::uint64_t;

struct Policy {
    Word mode, seed;
    std::size_t operator()(Word key) const noexcept {
        if (mode == 1) return 31;
        if (mode == 2) return key & 3;
        Word h = seed;
        for (unsigned i = 0; i < 8; ++i) {
            h = std::rotl(h ^ (key & 255), 9) * 1099511628211ULL;
            key >>= 8;
        }
        return h;
    }
};
extern "C" bool churn_history(Word mode, Word n, Word rounds, Word seed, Word *out) {
    if (mode > 2) return false;
    std::unordered_map<Word, Word, Policy> map(0, Policy{mode, seed});
    map.reserve(n);
    Word h = 7;
    auto put = [&](Word key) { return map.emplace(key, key * 17 + 39).second; };
    auto take = [&](Word key) {
        auto it = map.find(key);
        if (it == map.end()) return false;
        Word observed = it->second;
        auto node = map.extract(it);
        if (node.mapped() != observed) return false;
        h = (h * 33 + node.key()) * 33 + observed;
        return true;
    };
    for (Word wave = 0; wave < rounds; ++wave) {
        Word base = wave * (2 * n + 1);
        for (Word i = 0; i < n; ++i) if (!put(base + i)) return false;
        for (Word i = 0; i < n; i += 2) if (!take(base + i)) return false;
        for (Word i = 0; i < n; i += 2) if (!put(base + n + i)) return false;
        for (Word i = 0; i < n; ++i) if (!take(base + i + (i % 2 == 0 ? n : 0))) return false;
    }
    *out = h;
    return true;
}
