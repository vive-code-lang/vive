#pragma once
#include "element.hpp"

namespace queue_control {
// A fixed contiguous backing gives the C++ control the same head, spare capacity
// and two physical runs as the Vive and Rust collections.
template<class T> class Ring {
    std::vector<T> slots_;
    std::size_t head_ = 0, count_ = 0;
public:
    explicit Ring(std::size_t capacity) : slots_(capacity) {}
    T &operator[](std::size_t index) { return slots_[(head_ + index) % slots_.size()]; }
    std::size_t size() const { return count_; }
    std::size_t capacity() const { return slots_.size(); }
    std::size_t first_run() const { return std::min(count_, capacity() - head_); }
    void push_front(T value) {
        head_ = head_ ? head_ - 1 : capacity() - 1;
        slots_[head_] = std::move(value); ++count_;
    }
    void push_back(T value) { (*this)[count_++] = std::move(value); }
    T pop_front() {
        T value = std::move(slots_[head_]); head_ = (head_ + 1) % capacity(); --count_; return value;
    }
    T pop_back() { return std::move((*this)[--count_]); }
    void reserve_exact(std::size_t capacity) {
        if (capacity <= slots_.size()) return;
        resize_storage(capacity);
    }
    void resize_storage(std::size_t capacity) {
        if (capacity == slots_.size()) return;
        std::vector<T> next(capacity);
        for (std::size_t i = 0; i < count_; ++i) next[i] = std::move((*this)[i]);
        slots_ = std::move(next); head_ = 0;
    }
    void make_contiguous() {
        const std::size_t a = first_run(), b = count_ - a, gap = capacity() - count_;
        if (!b) return;
        auto begin = slots_.begin();
        if (gap >= a) {
            std::move_backward(begin, begin + b, begin + count_);
            std::move(begin + head_, slots_.end(), begin);
            head_ = 0;
        } else if (gap >= b) {
            std::move(begin + head_, slots_.end(), begin + b);
            std::move(begin, begin + b, begin + count_);
            head_ = b;
        } else {
            std::rotate(begin, begin + head_, slots_.end());
            head_ = 0;
        }
    }
};
} // namespace queue_control
