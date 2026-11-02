#include "element.hpp"
#include <span>

using namespace queue_control;

static std::span<const Word> words(const Owner &owner) {
    return {owner.data->data(), owner.size};
}

static bool less_key(Word a, Word b) { return a < b; }
static bool less_key(const Owner &a, const Owner &b) {
    return std::ranges::lexicographical_compare(words(a), words(b));
}

static bool equal_key(Word a, Word b) { return a == b; }
static bool equal_key(const Owner &a, const Owner &b) {
    return std::ranges::equal(words(a), words(b));
}

template<class T>
static Word search(Word n, Word mode) {
    const Word pivot = mode & 1 ? n / 4 : 0;
    const bool external = mode >= 2 && mode < 6;
    std::deque<T> ring;
    std::vector<T> queries;
    if (external) queries.reserve(n);
    for (Word i = 0; i < n; ++i) {
        const Word id = i < pivot ? pivot - i - 1 : i;
        auto value = make<T>(2 * (id / 4));
        if (i < pivot) ring.push_front(std::move(value));
        else ring.push_back(std::move(value));
        if (external) queries.push_back(make<T>(2 * (i / 4) + (i & 1)));
    }
    Word digest = 7;
    const auto less = [](const T &a, const T &b) { return less_key(a, b); };
    for (Word i = 0; mode >= 2 && i < n; ++i) {
        const Word index = mode < 4 ? i : (i * 2654435761 + 109) & (n - 1);
        const T &needle = external ? queries[index] : ring[index];
        const auto it = i % 3 == 1 ? std::upper_bound(ring.cbegin(), ring.cend(), needle, less)
                                   : std::lower_bound(ring.cbegin(), ring.cend(), needle, less);
        const bool hit = i % 3 == 2 && it != ring.cend() && equal_key(*it, needle);
        digest = (digest * 33 + static_cast<Word>(it - ring.cbegin())) * 33 + hit;
    }
    while (!queries.empty()) {
        digest = digest * 33 + tag(queries.back());
        queries.pop_back();
    }
    return drain(ring, digest);
}

extern "C" bool run_search_word(Word n, Word mode, Word *result) {
    *result = search<Word>(n, mode);
    return true;
}

extern "C" bool run_search_owner(Word n, Word mode, Word *result) {
    *result = search<Owner>(n, mode);
    return true;
}
