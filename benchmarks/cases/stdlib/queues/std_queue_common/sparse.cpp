#include <algorithm>
#include <cstdint>
#include <memory>
#include <vector>

using Word = std::uint64_t;

extern "C" bool run_sparse(Word cap, Word target, Word cut, Word mask, Word *out) {
    std::vector<std::unique_ptr<Word>> cells(cap);
    for (Word i = 0; i < cap; ++i) if (mask & (Word(1) << i)) cells[i] = std::make_unique<Word>(i + 10);
    const bool ok = cut <= cap;
    if (ok && target > cap) {
        cells.resize(target);
        std::move_backward(cells.begin() + cut, cells.begin() + cap, cells.end());
    }
    Word h = ok ? 17 : 31;
    for (auto &cell : cells) { h = 33 * h + (cell ? *cell : 0); cell.reset(); }
    *out = h; return true;
}
