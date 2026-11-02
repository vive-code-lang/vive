#include <array>
#include <cstdint>
#include <numeric>
#include <vector>

using Word = std::uint64_t;
static Word finish(const std::vector<Word> &values, Word digest) {
    for (auto it = values.rbegin(); it != values.rend(); ++it) digest = digest * 33 + *it;
    return digest;
}

extern "C" bool cpp_vector_pop(Word n, Word mode, Word seed, Word spare, Word *out) {
    std::vector<Word> values;
    values.reserve(n + spare);
    for (Word i = 0; i < n; ++i) values.push_back(seed + i);
    Word h = 7;
    if (!values.empty()) {
        values.back() ^= 256;
        if (mode == 1 || (mode >= 2 && !(values.back() & 1))) {
            h = (h + 1) * 33 + values.back();
            values.pop_back();
        }
    }
    *out = finish(values, h);
    return true;
}

extern "C" bool cpp_vector_resize(Word n, Word cap, Word target, Word seed, Word *out) {
    std::vector<Word> values;
    if (target > values.max_size()) return false;
    values.reserve(cap);
    for (Word i = 0; i < n; ++i) values.push_back(seed + i);
    if (target < n) values.resize(target);
    else {
        values.reserve(target);
        for (Word i = n; i < target; ++i) values.push_back(seed + i);
    }
    *out = finish(values, 231 + (target > n ? target - n : 0));
    return true;
}

extern "C" bool cpp_vector_extract(Word n, Word first, Word end, Word action, Word *out) {
    if (action < 4 && (first > end || end > n)) return false;
    std::vector<Word> values(n);
    std::iota(values.begin(), values.end(), Word{0});
    Word calls = 0, removed = 7;
    const Word mode = action & 3;
    if (action >= 4) { first = 0; end = n; }
    bool stopped = false;
    Word write = first;
    for (Word i = first; i < end; ++i) {
        Word value = values[i];
        if (!stopped) {
            value ^= 256;
            ++calls;
            if (mode != 0 && (mode != 2 || !(value & 1))) {
                removed = removed * 33 + value;
                stopped = action < 4 && mode == 3;
                continue;
            }
        }
        values[write++] = value;
    }
    values.erase(values.begin() + write, values.begin() + end);
    *out = finish(values, removed * 33 + calls);
    return true;
}

extern "C" bool cpp_vector_splice(Word n, Word first, Word end, Word added, Word *out) {
    if (first > end || end > n) return false;
    std::vector<Word> values(n), donor(added);
    std::iota(values.begin(), values.end(), Word{1});
    std::iota(donor.begin(), donor.end(), 4 * n);
    Word h = 7;
    for (Word i = first; i < end; ++i) h = h * 33 + values[i];
    auto pos = values.erase(values.begin() + first, values.begin() + end);
    values.insert(pos, donor.begin(), donor.end());
    *out = finish(values, h);
    return true;
}

template<std::size_t Width>
static Word flatten_rows(Word n) {
    std::vector<std::array<Word, Width>> rows;
    rows.reserve(n);
    for (Word i = 0; i < n; ++i) {
        std::array<Word, Width> row{};
        for (std::size_t j = 0; j < Width; ++j) row[j] = (i * Width + j) * 5 + 11;
        rows.push_back(row);
    }
    Word digest = (rows.size() + rows.capacity()) * Width;
    for (auto row = rows.rbegin(); row != rows.rend(); ++row)
        for (auto word = row->rbegin(); word != row->rend(); ++word) digest = digest * 33 + *word;
    return digest;
}

extern "C" bool cpp_vector_flatten(Word width, Word n, Word *out) {
    switch (width) {
        case 0: *out = flatten_rows<0>(n); break;
        case 1: *out = flatten_rows<1>(n); break;
        case 3: *out = flatten_rows<3>(n); break;
        case 8: *out = flatten_rows<8>(n); break;
        default: return false;
    }
    return true;
}
