#include <algorithm>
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
Word tag(const Owner &value) { return value.data[0]; }

template<class Make>
Word lifecycle(Word n, Word mode, Make make) {
    std::vector<decltype(make(n))> heap;
    heap.reserve(n);
    auto fill = [&](Word count) {
        for (Word value = count; value != 0; --value) {
            heap.push_back(make(value));
            std::push_heap(heap.begin(), heap.end());
        }
    };
    fill(n);
    Word result = 7;
    if (mode != 0) {
        Word first = 0, last = heap.size(), visits = n;
        if (mode == 4) visits = 0;
        if (mode == 5) visits = std::min<Word>(n, 16);
        if (mode == 6) visits = n / 2;
        for (Word step = 0; step < visits; ++step) {
            bool back = mode == 2 || (mode != 1 && step % 2);
            auto value = std::move(heap[back ? --last : first++]);
            result = result * 33 + tag(value);
        }
        heap.clear();
        if (mode == 7) fill(n / 2);
    }
    return result * 33 + heap.size();
}
}

extern "C" bool run_drain_word(Word n, Word mode, Word *result) {
    *result = lifecycle(n, mode, [](Word value) { return value; });
    return true;
}

extern "C" bool run_drain_owner(Word n, Word mode, Word *result) {
    *result = lifecycle(n, mode, [](Word value) {
        return Owner{std::unique_ptr<Word[]>(new Word[2]{value, value ^ 90}), 2};
    });
    return true;
}
