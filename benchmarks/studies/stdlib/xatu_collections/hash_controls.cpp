#include <cstdint>
#include <unordered_map>
#include <vector>

using Word = std::uint64_t;
extern "C" bool map_phase_mark(Word);

static Word key(Word x, Word shape) {
    if (shape == 1) {
        x = (x ^ (x >> 30)) * UINT64_C(13787848793156543929);
        x = (x ^ (x >> 27)) * UINT64_C(10723151780598845931);
        return x ^ (x >> 31);
    }
    return shape == 2 ? x << 8 : x;
}

extern "C" bool cpp_phases(Word count, Word batch, Word salt, Word reserve, Word shape, Word *out) {
    std::vector<std::unordered_map<Word, Word>> tables(batch);
    if (reserve)
        for (auto &table : tables) table.reserve(reserve);
    map_phase_mark(1);
    for (Word j = 0; j < batch; ++j)
        for (Word i = 0; i < count; ++i) {
            auto k = key(salt + (j & 255) + i, shape);
            tables[j].emplace(k, k ^ 90);
        }
    map_phase_mark(2);
    Word h = 7;
    map_phase_mark(3);
    for (Word j = 0; j < batch; ++j)
        for (Word i = 0; i < count; ++i) {
            auto it = tables[j].find(key(salt + (j & 255) + i, shape));
            if (it == tables[j].end()) return false;
            h = h * 33 + it->second;
        }
    map_phase_mark(4);
    map_phase_mark(5);
    decltype(tables)().swap(tables);
    map_phase_mark(6);
    *out = h;
    return true;
}
