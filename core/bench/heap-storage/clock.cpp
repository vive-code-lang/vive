#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <vector>

namespace {
using Word = std::uint64_t;

struct Owner {
    std::unique_ptr<Word[]> data;
    std::size_t size;

    friend bool operator<(const Owner &left, const Owner &right) {
        return std::lexicographical_compare(left.data.get(), left.data.get() + left.size,
                                            right.data.get(), right.data.get() + right.size);
    }
};

Word tag(Word value) { return value; }
Word tag(const Owner &owner) { return owner.data[0]; }

template<class Make>
Word lifecycle(Word n, Word mode, Make make) {
    Word initial = n;
    Word extra = 0;
    if (mode == 4 || mode == 5) {
        initial = n / 2;
        extra = n - initial;
    }
    if (mode == 3 || mode == 7) extra = n;
    if (mode == 7) initial = 0;
    std::vector<decltype(make(0))> heap;
    heap.reserve(mode == 7 ? n : initial);
    auto push = [&](Word i) {
        heap.push_back(make(i * 2654435761 + 97));
        std::push_heap(heap.begin(), heap.end());
    };
    for (Word i = 0; i < initial; ++i) push(i);
    Word h = 7;
    if (mode == 1 || mode == 7) {
        Word sum = 0;
        for (const auto &item : heap) sum += tag(item);
        h = h * 33 + sum;
    }
    if (mode == 2 || mode == 3) heap.clear();
    if (mode == 4 || mode == 5) heap.reserve(n);
    if (mode == 6) heap.reserve(heap.size());
    h = h * 33 + heap.size();
    for (Word i = initial; i < initial + extra; ++i) push(i);
    while (!heap.empty()) {
        std::pop_heap(heap.begin(), heap.end());
        h = h * 33 + tag(heap.back());
        heap.pop_back();
    }
    return h;
}
}

extern "C" bool run_heap_word(Word n, Word mode, Word *out) {
    *out = lifecycle(n, mode, [](Word x) { return x; });
    return true;
}

extern "C" bool run_heap_owner(Word n, Word mode, Word *out) {
    *out = lifecycle(n, mode, [](Word x) {
        return Owner{std::unique_ptr<Word[]>(new Word[2]{x, x ^ 90}), 2};
    });
    return true;
}
