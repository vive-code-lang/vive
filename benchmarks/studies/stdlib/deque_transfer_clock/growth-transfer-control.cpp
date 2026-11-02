#include <array>
#include <cstdint>
#include <deque>
#include <iterator>
#include <memory>
#include <utility>

using Word = std::uint64_t;

template <class T, class Make>
static void fill(std::deque<T>& queue, Word count, Word first, Word front, Make make) {
    for (Word i = 0; i < count; ++i) {
        auto item = make((first + i) * 2654435761ULL + 97);
        if (i < front)
            queue.push_front(std::move(item));
        else
            queue.push_back(std::move(item));
    }
}

template <class T, class Make, class Tag>
static Word lifecycle(Word n, Word mode, Make make, Tag tag) {
    Word left_count = n;
    Word right_count = 0;
    if (mode >= 1 && mode <= 4) {
        left_count = mode == 4 ? n / 8 : n / 2;
        right_count = n - left_count;
    } else if (mode == 8) {
        left_count = n / 2 - n / 8;
    }
    std::deque<T> left;
    std::deque<T> right;
    fill(left, left_count, 0, left_count / 4, make);
    fill(right, right_count, left_count, right_count - right_count / 4, make);
    if (mode >= 2 && mode <= 4) {
        left.insert(left.end(), std::make_move_iterator(right.begin()), std::make_move_iterator(right.end()));
        right.clear();
    } else if (mode == 5) {
        auto cut = left.begin() + n / 2;
        right.insert(right.end(), std::make_move_iterator(cut), std::make_move_iterator(left.end()));
        left.erase(cut, left.end());
    } else if (mode == 6) {
        left.swap(right);
    } else if (mode == 8) {
        fill(left, n - left_count, left_count, 0, make);
    }
    Word digest = 7;
    for (auto* queue : {&right, &left}) {
        digest = digest * 33 + queue->size();
        while (!queue->empty()) {
            digest = digest * 33 + tag(queue->front());
            queue->pop_front();
        }
    }
    return digest;
}

extern "C" bool run_ring_word(Word n, Word mode, Word* out) {
    *out = lifecycle<Word>(n, mode, [](Word x) { return x; }, [](Word x) { return x; });
    return true;
}

extern "C" bool run_ring_owner(Word n, Word mode, Word* out) {
    using Payload = std::array<Word, 2>;
    *out = lifecycle<std::unique_ptr<Payload>>(
        n, mode, [](Word x) { return std::make_unique<Payload>(Payload{x, x ^ 90}); },
        [](const auto& payload) { return (*payload)[0]; });
    return true;
}
