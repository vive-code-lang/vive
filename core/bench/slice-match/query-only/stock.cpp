#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <span>
#include <vector>

namespace {
using Word = std::uint64_t;

#if OWNER
struct Cell {
    std::unique_ptr<Word[]> data;
    std::size_t size;

    friend bool operator==(const Cell &a, const Cell &b) {
        return std::equal(a.data.get(), a.data.get() + a.size,
                          b.data.get(), b.data.get() + b.size);
    }

    friend bool operator<(const Cell &a, const Cell &b) {
        return std::lexicographical_compare(a.data.get(), a.data.get() + a.size,
                                            b.data.get(), b.data.get() + b.size);
    }
};

Cell make_cell(Word value) {
    return {std::unique_ptr<Word[]>(new Word[2]{value, value ^ 90}), 2};
}
#else
using Cell = Word;
Cell make_cell(Word value) { return value; }
#endif

struct Fixture {
    std::vector<Cell> data;
    std::vector<Cell> pattern;
};

Word key(Word i) { return i * 33 + 7; }

bool prefix(std::span<const Cell> data, std::span<const Cell> pattern) {
    return pattern.size() <= data.size() && std::equal(pattern.begin(), pattern.end(), data.begin());
}
}

extern "C" Fixture *state_make(Word n, Word mode) {
    auto state = std::make_unique<Fixture>();
    const Word k = mode == 1 ? 1 : mode >= 2 && mode <= 5 ? n / 2 : 0;
    const Word base = mode == 1 ? n - 1 : mode == 3 ? n - k : 0;
    state->data.reserve(n);
    state->pattern.reserve(k);
    for (Word i = 0; i < n; ++i)
        state->data.push_back(make_cell(mode == 7 && i + 1 == n ? 0 : key(i)));
    for (Word i = 0; i < k; ++i) {
        Word value = key(base + i);
        if (mode == 4 && i + 1 == k) value ^= 1024;
        state->pattern.push_back(make_cell(value));
    }
    return state.release();
}

extern "C" bool state_query(const Fixture *state, Word mode, Word *result) {
    const std::span<const Cell> data = state->data, pattern = state->pattern;
    switch (mode) {
    case 0: *result = 7; break;
    case 1: *result = 13 + (std::find(data.begin(), data.end(), pattern.front()) != data.end()); break;
    case 2:
    case 4: *result = 13 + prefix(data, pattern); break;
    case 3:
        *result = 13 + (pattern.size() <= data.size() &&
                        std::equal(pattern.begin(), pattern.end(), data.last(pattern.size()).begin()));
        break;
    case 5: *result = prefix(data, pattern) ? 97 + data.subspan(pattern.size()).size() : 47; break;
    case 6:
    case 7: *result = 13 + std::is_sorted(data.begin(), data.end()); break;
    default: return false;
    }
    return true;
}

extern "C" void state_drop(Fixture *state) { delete state; }
