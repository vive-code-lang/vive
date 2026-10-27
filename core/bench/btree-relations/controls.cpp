#include <algorithm>
#include <cstdint>
#include <set>

using Word = std::uint64_t;
using Set = std::set<Word>;

static bool subset(const Set &a, const Set &b) {
    if (a.size() > b.size()) return false;
    if (a.empty()) return true;
    if (*a.begin() < *b.begin() || *a.rbegin() > *b.rbegin()) return false;
    if (a.size() <= b.size() / 16)
        return std::all_of(a.begin(), a.end(), [&](Word k) { return b.find(k) != b.end(); });
    return std::includes(b.begin(), b.end(), a.begin(), a.end());
}

static bool disjoint(const Set &a, const Set &b) {
    if (a.empty() || b.empty()) return true;
    if (*a.rbegin() < *b.begin() || *b.rbegin() < *a.begin()) return true;
    const Set &small = a.size() <= b.size() ? a : b;
    const Set &large = a.size() <= b.size() ? b : a;
    if (small.size() <= large.size() / 16)
        return std::none_of(small.begin(), small.end(), [&](Word k) { return large.find(k) != large.end(); });
    auto i = a.begin(), j = b.begin();
    while (i != a.end() && j != b.end()) {
        if (*i < *j) ++i;
        else if (*j < *i) ++j;
        else return false;
    }
    return true;
}

static Word ends(Word h, const Set &s) {
    h *= 33;
    if (!s.empty()) h = ((h + 1) * 33 + *s.begin()) * 33 + *s.rbegin();
    return h;
}

extern "C" bool run_set_relations(Word n, Word mode, Word *out) {
    Word scenario = mode / 2;
    bool skew = scenario == 3 || scenario == 4;
    Word size = skew ? (n + 31) / 32 : n;
    Word step = skew ? 64 : 2;
    Word base_a = scenario == 4 ? 4 * n : 0;
    Word base_b = scenario == 1 ? 1 : scenario == 2 ? 2 * n : 0;
    Set a, b;
    for (Word i = size; i > 0; --i) a.insert(base_a + (i - 1) * step);
    for (Word i = 0; i < n; ++i) b.insert(base_b + i * 2);
    Word h = 7 + size + n;
    if (mode & 1) {
        for (unsigned i = 0; i < (scenario == 5 ? 128u : 8u); ++i) {
            asm volatile("" : : "g"(&a), "g"(&b) : "memory");
            if (scenario == 5) h = ends(ends(h, a), b);
            else h = h * 33 + (scenario == 0 || scenario == 3 ? subset(a, b) : disjoint(a, b));
        }
    }
    *out = h;
    return true;
}
