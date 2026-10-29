#include <algorithm>
#include <cassert>
#include <cstdint>
#include <deque>
#include <memory>
#include <utility>
#include <vector>

#ifdef VIVE_CLOCK
extern "C" void resize_clock_start(), resize_clock_stop();
#endif

using Word = std::uint64_t;
#ifdef OWNED
struct Item {
    std::unique_ptr<Word[]> data;
    std::size_t size;
    explicit Item(Word key) : data(new Word[2]{key, key ^ 90}), size(2) {}
    Item(const Item& other) : data(new Word[other.size]), size(other.size) {
        std::copy_n(other.data.get(), size, data.get());
    }
    Item(Item&&) noexcept = default;
    Item& operator=(Item other) noexcept {
        data.swap(other.data);
        std::swap(size, other.size);
        return *this;
    }
};
static Word value(const Item& item) {
    assert((item.data[0] ^ item.data[1]) == 90);
    return item.data[0];
}
#else
using Item = Word;
static Word value(Item item) { return item; }
#endif
#ifdef RING
using Sequence = std::deque<Item>;
#else
using Sequence = std::vector<Item>;
#endif

extern "C" __attribute__((noinline)) Word resize_work(Sequence& seq, std::size_t target, Word method) {
    Word calls = 0;
    if (method == 0) {
        seq.resize(target, Item(60000));
    } else if (target < seq.size()) {
        seq.erase(seq.begin() + target, seq.end());
    } else {
#ifndef RING
        seq.reserve(target);
#endif
        while (seq.size() < target) seq.emplace_back(50000 + ++calls);
    }
    return calls;
}
extern "C" bool vive_resize(Word* out, std::size_t bytes, std::size_t n, std::size_t cap,
                            std::size_t pivot, std::size_t target, Word, Word method, Word* result) {
    Sequence seq;
#ifdef RING
    for (auto i = pivot; i != 0; --i) seq.emplace_front(i - 1);
#else
    assert(pivot == 0);
    seq.reserve(cap);
#endif
    for (auto i = pivot; i < n; ++i) seq.emplace_back(i);
#ifdef VIVE_CLOCK
    resize_clock_start();
#endif
    auto calls = resize_work(seq, target, method);
#ifdef VIVE_CLOCK
    resize_clock_stop();
#endif
    auto len = seq.size();
    assert(len <= bytes / sizeof(Word));
    for (auto i = len; i != 0; --i) {
        out[i - 1] = value(seq.back());
        seq.pop_back();
    }
    *result = (Word(len) << 32) | (calls << 3) | 1;
    return true;
}
