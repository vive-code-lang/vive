#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <deque>
#include <memory>
#include <unordered_map>
#include <unordered_set>
#include <utility>

namespace {
using Word = std::uint64_t;

struct Payload {
    std::unique_ptr<Word[]> data;
    std::size_t length;

    Payload(Word first, Word second) : data(new Word[2]{first, second}), length(2) {}
};

struct Key {
    Word group;
    Payload payload;

    bool operator==(const Key& other) const noexcept {
        return group == other.group && payload.length == other.payload.length &&
               std::equal(payload.data.get(), payload.data.get() + payload.length,
                          other.payload.data.get());
    }
};

struct Value {
    Word tag;
    Payload payload;
};

Key key(Word i) {
    return {i >> 3, {i & 1, (i >> 1) & 3}};
}

Value value(Word i, Word revision = 0) {
    return {i + 1000 + revision, {i ^ (90 + revision), i + 17 + revision}};
}

struct KeyHash {
    std::size_t operator()(const Key& k) const noexcept {
        Word h = 14695981039346656037ull;
        auto append = [&](Word w) { h = (h ^ w) * 1099511628211ull; };
        append(k.group);
        append(k.payload.length);
        for (std::size_t i = 0; i < k.payload.length; ++i) append(k.payload.data[i]);
        h = (h ^ (h >> 30)) * 13787848793156543929ull;
        h = (h ^ (h >> 27)) * 10723151780598845931ull;
        return h ^ (h >> 31);
    }
};

void fold(Word& digest, Word first, const Payload& payload) {
    if (payload.length < 2) std::abort();
    digest = 33 * digest + first;
    digest = 33 * digest + payload.data[0];
    digest = 33 * digest + payload.data[1];
}

template<class Container>
void fold_membership(Word& digest, const Container& items, Word n) {
    for (Word i = 0; i < n; ++i) digest = 33 * digest + items.contains(key(i));
    digest = 33 * digest + items.contains(key(n));
}
}

extern "C" bool run_deque(Word n, Word, Word* result) {
    std::deque<Value> items;
    Word digest = 0;
    auto take = [&](bool front) {
        Value removed = std::move(front ? items.front() : items.back());
        if (front) items.pop_front(); else items.pop_back();
        fold(digest, removed.tag, removed.payload);
    };
    for (Word i = 0; i < n; ++i) items.push_back(value(i));
    for (Word i = 0; i < n / 2; ++i) take(true);
    for (Word j = 0; j < n; ++j) {
        if (j % 2 == 0) items.push_front(value(n + j));
        else items.push_back(value(n + j));
    }
    for (Word j = 0; j < n; ++j) take(j % 2 != 0);
    *result = digest;
    return true;
}

extern "C" bool run_map(Word n, Word reserved, Word* result) {
    std::unordered_map<Key, Value, KeyHash> items;
    if (reserved) items.reserve(n);
    for (Word i = 0; i < n; ++i) items.try_emplace(key(i), value(i));
    for (Word i = 0; i < n; i += 2) items.insert_or_assign(key(i), value(i, 1));
    Word digest = 0;
    fold_membership(digest, items, n);
    for (Word i = 0; i < n; i += 2) {
        auto removed = items.extract(key(i));
        if (removed.empty()) return false;
        fold(digest, removed.mapped().tag, removed.mapped().payload);
    }
    *result = digest;
    return true;
}

extern "C" bool run_set(Word n, Word reserved, Word* result) {
    std::unordered_set<Key, KeyHash> items;
    if (reserved) items.reserve(n);
    for (Word i = 0; i < n; ++i) items.insert(key(i));
    for (Word i = 0; i < n; i += 2) items.insert(key(i));
    Word digest = 0;
    fold_membership(digest, items, n);
    for (Word i = 0; i < n; i += 2) {
        auto removed = items.extract(key(i));
        if (removed.empty()) return false;
        fold(digest, removed.value().group, removed.value().payload);
    }
    *result = digest;
    return true;
}
