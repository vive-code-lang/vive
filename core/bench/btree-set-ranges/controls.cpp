#include <cstdint>
#include <set>

using Word = std::uint64_t;
using Set = std::set<Word>;

static void walk(Set::const_iterator first, Set::const_iterator last, bool mixed, Word &h) {
    bool back = false;
    while (first != last) {
        Word key = back ? *--last : *first++;
        h = h * 33 + key;
        back ^= mixed;
    }
}

extern "C" bool run_set_ranges(Word n, Word mode, Word *out) {
    Set set;
    for (Word i = 0; i < n; ++i)
        set.insert(i % 2 == 0 ? i / 2 : n - i / 2 - 1);
    Word h = 7 + set.size();
    if (mode > 0 && mode < 4) {
        Word width = mode == 1 ? 1 : 16;
        for (Word i = 0; i < n; i += 16) {
            Word lo = (i * 4093 + 17) & (n - 1);
            walk(set.lower_bound(lo), set.lower_bound(lo + width), mode == 3, h);
        }
    } else if (mode >= 4) {
        for (Word pass = 0; pass < (mode == 4 ? 1u : 16u); ++pass)
            walk(set.begin(), set.end(), true, h);
    }
    *out = h;
    return true;
}
