#include <array>
#include <cstdint>
#include <functional>
#include <memory>
#include <unordered_set>
#include <utility>

using Word = std::uint64_t;
using Owned = std::unique_ptr<std::array<Word, 2>>;

struct OwnerHash {
    std::size_t operator()(const Owned &key) const {
        return std::hash<Word>{}((*key)[0]) ^ (std::hash<Word>{}((*key)[1]) << 1);
    }
};

struct OwnerEqual {
    bool operator()(const Owned &left, const Owned &right) const {
        return *left == *right;
    }
};

static Word replacement_id(Word n, Word mode, Word i) {
    switch (mode) {
    case 1: return 2 * i;
    case 2: return 2 * ((i * 4099) & (n - 1));
    case 4: return 2 * i + (i & 1);
    case 5: return 0;
    default: return 2 * i + 1;
    }
}

template<class Set, class Make>
static Word replace(Word n, Word mode, Make make) {
    Set set;
    set.reserve(mode == 6 ? n : 2 * n);
    for (Word i = 0; i < n; ++i) set.insert(make(2 * i));
    Word digest = 7;
    if (mode) {
        for (Word i = 0; i < n; ++i) {
            auto key = make(replacement_id(n, mode, i));
            auto resident = set.find(key);
            bool present = resident != set.end();
            if (present) {
                auto node = set.extract(resident);
                node.value() = std::move(key);
                set.insert(std::move(node));
            } else {
                set.insert(std::move(key));
            }
            digest = digest * 33 + present;
        }
    }
    return digest * 33 + set.size();
}

extern "C" bool run_replace_word(Word n, Word mode, Word *result) {
    *result = replace<std::unordered_set<Word>>(n, mode, [](Word tag) { return tag; });
    return true;
}

extern "C" bool run_replace_owner(Word n, Word mode, Word *result) {
    using Set = std::unordered_set<Owned, OwnerHash, OwnerEqual>;
    *result = replace<Set>(n, mode, [](Word tag) {
        return std::make_unique<std::array<Word, 2>>(std::array<Word, 2>{tag, tag ^ 90});
    });
    return true;
}
