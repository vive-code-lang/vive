#pragma once
#include <algorithm>
#include <array>
#include <cstdint>
#include <deque>
#include <memory>
#include <type_traits>
#include <vector>

namespace queue_control {
using Word = std::uint64_t;
using FixedOwner = std::unique_ptr<std::array<Word, 2>>;
struct Owner {
    FixedOwner data;
    std::size_t size;
    const auto &operator*() const { return *data; }
};

template<class T> T make(Word value) {
    if constexpr (std::is_same_v<T, Word>) return value;
    else {
        auto data = std::make_unique<std::array<Word, 2>>(std::array<Word, 2>{value, value ^ 90});
        if constexpr (std::is_same_v<T, FixedOwner>) return data;
        else return {std::move(data), 2};
    }
}
template<class T> Word tag(const T &value) {
    if constexpr (std::is_same_v<T, Word>) return value;
    else return (*value)[0];
}
template<class T, class Value>
void fill(std::deque<T> &queue, Word count, Word front, Value value) {
    for (Word i = 0; i < count; ++i) {
        if (i < front) queue.push_front(make<T>(value(i)));
        else queue.push_back(make<T>(value(i)));
    }
}
inline auto shuffled(Word base) {
    return [base](Word i) { return (base + i) * 2654435761ULL + 97; };
}
template<class T> T take(std::deque<T> &queue, bool back) {
    T item = std::move(back ? queue.back() : queue.front());
    if (back) queue.pop_back(); else queue.pop_front();
    return item;
}
template<class T> Word drain(std::deque<T> &queue, Word h = 7) {
    while (!queue.empty()) h = h * 33 + tag(take(queue, false));
    return h;
}
} // namespace queue_control
