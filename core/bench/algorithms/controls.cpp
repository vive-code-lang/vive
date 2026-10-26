#include <algorithm>
#include <cstdint>
#include <memory>
#include <vector>

namespace {
using Word = std::uint64_t;
Word fold(Word state, Word value) { return state * 33 + value; }

struct Ticket {
    Word rank;
    std::unique_ptr<Word[]> data;
    std::size_t length;

    explicit Ticket(Word id) : rank(((id * 2654435761ull) >> 8) & 63),
        data(new Word[2]{id, id ^ 90}), length(2) {}

    bool operator<(const Ticket& other) const {
        if (rank != other.rank) return rank < other.rank;
        return std::lexicographical_compare(data.get(), data.get() + length,
                                            other.data.get(), other.data.get() + other.length);
    }
};
}  // namespace

extern "C" bool run_search(Word n, Word shuffled, Word* out) {
    std::vector<Word> data(n);
    for (Word i = 0; i < n; ++i) data[i] = i & ~Word{1};
    Word digest = 0;
    for (Word i = 0; i < n; ++i) {
        Word key = shuffled ? (i * 2654435761ull + 109) & (n - 1) : i;
        auto it = std::lower_bound(data.begin(), data.end(), key);
        bool found = it != data.end() && *it == key;
        digest = fold(fold(digest, it - data.begin()), found);
    }
    *out = digest;
    return true;
}

extern "C" bool run_heap(Word n, Word reserved, Word* out) {
    std::vector<Ticket> heap;
    if (reserved) heap.reserve(n);
    auto push = [&](Word id) {
        heap.emplace_back(id);
        std::push_heap(heap.begin(), heap.end());
    };
    auto pop = [&](Word digest) {
        std::pop_heap(heap.begin(), heap.end());
        const auto& item = heap.back();
        digest = fold(fold(fold(digest, item.rank), item.data[0]), item.data[1]);
        heap.pop_back();
        return digest;
    };
    for (Word i = 0; i < n; ++i) push(i);
    Word digest = 0;
    for (Word i = 0; i < n / 2; ++i) digest = pop(digest);
    for (Word i = n; i < n + n / 2; ++i) push(i);
    if (heap.size() != n) return false;
    while (!heap.empty()) digest = pop(digest);
    *out = digest;
    return true;
}

extern "C" bool run_stable(Word n, Word mode, Word* out) {
    std::vector<Ticket> values;
    values.reserve(n);
    for (Word i = 0; i < n; ++i) {
        values.emplace_back(i);
        if (mode == 1) values.back().rank = i >> 3;
        else if (mode == 2) values.back().rank = (n - i - 1) >> 3;
        else if (mode != 0) values.back().rank = 0;
    }
    std::stable_sort(values.begin(), values.end(), [](const Ticket& a, const Ticket& b) { return a.rank < b.rank; });
    Word digest = 1;
    while (!values.empty()) {
        const auto& item = values.back();
        digest = fold(fold(fold(digest, item.rank), item.data[0]), item.data[1]);
        values.pop_back();
    }
    *out = digest;
    return true;
}
