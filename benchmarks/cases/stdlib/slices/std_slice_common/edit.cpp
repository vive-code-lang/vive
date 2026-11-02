#include "mutation.hpp"
#if OWNER
struct Item {
    std::unique_ptr<Word[]> payload;
    std::size_t length;
    explicit Item(Word value) : payload(new Word[1]{value}), length(1) {}
};
static Word& word(Item& item) { return item.payload[0]; }
#else
using Item = Word;
static Word& word(Item& item) { return item; }
#endif

extern "C" bool vive_mutation(Word n, Word cut, Word direction, Word *result) {
    if (n == UINT64_MAX) return slice_clock_elapsed(cut, result);
    std::vector<Item> data;
    data.reserve(n);
    for (Word i=1; i<=n; ++i) data.emplace_back(i);
    rotation_meter(1);
    auto view = std::span(data).subspan(cut);
    if (direction == 2) {
        Word at = 0;
        for (Word i=0; i<view.size(); ++i) {
            word(view[at]) += i+1;
            at = (at+17) & (view.size()-1);
        }
    } else if (direction == 1) {
        Word increment = 0;
        for (auto i=view.rbegin(); i!=view.rend(); ++i) word(*i) += ++increment;
    } else {
        Word increment = 0;
        for (auto& cell : view) word(cell) += ++increment;
    }
    rotation_meter(0);
    Word h = 7;
    for (auto i=data.rbegin(); i!=data.rend(); ++i) h = h*33+word(*i);
    *result = h;
    return true;
}
