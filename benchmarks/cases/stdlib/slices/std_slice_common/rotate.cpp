#include "mutation.hpp"
#if OWNER
struct Cell {
    std::unique_ptr<Word[]> data;
    std::size_t size;
    explicit Cell(Word value) : data(new Word[1]{value}), size(1) {}
};
static Word tag(const Cell& x) { return x.data[0]; }
#else
using Cell = Word;
static Word tag(Cell x) { return x; }
#endif
extern "C" bool vive_rotate_case(Word n, Word outer, Word amount, Word right, Word *out) {
    if (n == UINT64_MAX) return slice_clock_elapsed(outer, out);
    std::vector<Cell> items;
    items.reserve(n);
    for (Word i=1; i<=n; ++i) items.emplace_back(i);
    rotation_meter(1);
    auto view = std::span(items).subspan(outer);
    std::rotate(view.begin(), view.begin()+(right ? view.size()-amount : amount), view.end());
    rotation_meter(0);
    Word h = 7;
    for (auto i=items.rbegin(); i!=items.rend(); ++i) h=h*33+tag(*i);
    *out=h;
    return true;
}
