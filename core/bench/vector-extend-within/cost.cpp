#include <algorithm>
#include <cassert>
#include <cstdint>
#include <memory>
#include <vector>

using Word = std::uint64_t;
#ifdef OWNED
struct Item {
    std::unique_ptr<Word[]> data;
    std::size_t size;
    explicit Item(Word i) : data(new Word[2]{i, i * 257 + 19}), size(2) {}
    Item(const Item& source) : data(new Word[source.size]), size(source.size) {
        std::copy_n(source.data.get(), size, data.get());
    }
    Item(Item&&) noexcept = default;
};
static Word tag(const Item& item) {
    assert(item.data[1] == item.data[0] * 257 + 19);
    return item.data[0];
}
#else
using Item = Word;
static Word tag(Item item) { return item; }
#endif
#ifdef WITHIN_CLOCK
extern "C" void within_start(), within_stop();
#endif

extern "C" __attribute__((noinline)) void within_work(std::vector<Item>& vec,
                                                     std::size_t first, std::size_t stop) {
    vec.reserve(vec.size() + (stop - first));
    for (auto i = first; i < stop; ++i) vec.push_back(vec[i]);
}

extern "C" bool vive_within(Word* out, std::size_t bytes, std::size_t n, std::size_t cap,
                            std::size_t first, std::size_t stop, Word* result) {
    std::vector<Item> vec;
    vec.reserve(cap);
    for (std::size_t i = 0; i < n; ++i) vec.emplace_back(i);
#ifdef WITHIN_CLOCK
    within_start();
#endif
    within_work(vec, first, stop);
#ifdef WITHIN_CLOCK
    within_stop();
#endif
    *result = vec.size();
    assert(vec.size() <= bytes / sizeof(Word));
    for (auto i = vec.size(); i; --i) {
        out[i-1] = tag(vec.back());
        vec.pop_back();
    }
    return true;
}
