#include <array>
#include <cstdint>
#include <memory>
#include <vector>
using Word = std::uint64_t;
using Owner = std::unique_ptr<std::array<Word, 2>>;

static Owner duty(Word tag) { return std::make_unique<std::array<Word, 2>>(std::array<Word, 2>{tag, tag ^ 90}); }
extern "C" bool visit(Word mask, Word replace, Word *out) {
    std::vector<Owner> cells(8);
    for (Word i = 0; i < cells.size(); ++i)
        if (mask & (1ULL << i)) cells[i] = duty(i + 10);
    std::array<Owner *, 2> selected{};
    Word count = 0;
    for (auto &cell : cells) if (cell && count < 2) selected[count++] = &cell;
    if (count == 2) {
        if (replace) *selected[0] = duty(90);
        else std::swap(*selected[0], *selected[1]);
    }
    Word sum = 0;
    for (Word i = 0; i < cells.size(); ++i)
        if (cells[i]) sum = sum * 257 + i + (*cells[i])[0];
    *out = sum * 257 + count;
    return true;
}
