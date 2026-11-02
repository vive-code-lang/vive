#include "word_ring.hpp"

using namespace queue_control;

static Word length(Word n, Word mode) { return mode == 2 ? n / 16 : mode == 4 ? 0 : n / 2; }
static Word floor(Word n, Word mode) { return mode == 0 ? n : mode == 3 ? n - n / 4 : 0; }
static Word witness(Word capacity, Word n, Word mode) {
    return (7 * 33 + 1) * 33 + (capacity >= std::max(length(n, mode), floor(n, mode)));
}
template<class T, bool Heap> Word shrink_vector(Word n, Word mode) {
    std::vector<T> seq; seq.reserve(n);
    const auto less = [](const T &a, const T &b) { return tag(a) < tag(b); };
    const Word live = length(n, mode), minimum = floor(n, mode);
    for (Word i = 0; i < live; ++i) {
        seq.push_back(make<T>(i));
        if constexpr (Heap) std::push_heap(seq.begin(), seq.end(), less);
    }
    if (!minimum) seq.shrink_to_fit();
    else if (minimum < seq.capacity()) {
        std::vector<T> smaller; smaller.reserve(std::max(live, minimum));
        for (T &item : seq) smaller.push_back(std::move(item));
        seq.swap(smaller);
    }
    Word h = witness(seq.capacity(), n, mode);
    while (!seq.empty()) {
        if constexpr (Heap) std::pop_heap(seq.begin(), seq.end(), less);
        h = 33 * h + tag(seq.back());
        seq.pop_back();
    }
    return h;
}
template<class T> Word shrink_deque(Word n, Word mode) {
    Ring<T> queue(n);
    const Word live = length(n, mode);
    for (Word i = 0; i < live; ++i) {
        if (i < live / 2) queue.push_front(make<T>(i)); else queue.push_back(make<T>(i));
    }
    queue.resize_storage(std::max(live, floor(n, mode)));
    Word h = witness(queue.capacity(), n, mode);
    while (queue.size()) h = h * 33 + tag(queue.pop_front());
    return h;
}
extern "C" bool run_seq_vector_word(Word n, Word mode, Word *out) { *out = shrink_vector<Word, false>(n, mode); return true; }
extern "C" bool run_seq_vector_owner(Word n, Word mode, Word *out) { *out = shrink_vector<Owner, false>(n, mode); return true; }
extern "C" bool run_seq_heap_word(Word n, Word mode, Word *out) { *out = shrink_vector<Word, true>(n, mode); return true; }
extern "C" bool run_seq_heap_owner(Word n, Word mode, Word *out) { *out = shrink_vector<Owner, true>(n, mode); return true; }
extern "C" bool run_seq_deque_word(Word n, Word mode, Word *out) { *out = shrink_deque<Word>(n, mode); return true; }
extern "C" bool run_seq_deque_owner(Word n, Word mode, Word *out) { *out = shrink_deque<Owner>(n, mode); return true; }
