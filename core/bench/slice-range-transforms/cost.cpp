#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <memory>
#include <vector>

using Word = std::uint64_t;
struct Owner {
    std::unique_ptr<Word[]> data;
    std::size_t size;
    explicit Owner(Word tag) : data(new Word[2]{tag, tag ^ 90}), size(2) {}
};
static_assert(sizeof(Owner) == 16 && alignof(Owner) == 8);
static_assert(sizeof(Word) == 8 && alignof(Word) == 8);
#ifdef OWNED
using Item = Owner;
static Word tag(const Owner& item) { return item.data[0]; }
#else
using Item = Word;
static Word tag(Word item) { return item; }
#endif
using Bank = std::vector<Item>;

static bool matches(Word a, Word b, Word left, Word c, Word d, Word right) {
    return a <= b && b <= left && c <= d && d <= right && b-a == d-c;
}
extern "C" __attribute__((noinline)) bool xatu_separate(Bank& left, Word a, Word b,
                                                          Bank& right, Word c, Word d) {
    if (!matches(a, b, left.size(), c, d, right.size())) return false;
    if (a != b) std::swap_ranges(left.begin()+a, left.begin()+b, right.begin()+c);
    return true;
}
extern "C" __attribute__((noinline)) bool xatu_disjoint(Bank& left, Word a, Word b,
                                                        Word c, Word d) {
    if (!matches(a, b, left.size(), c, d, left.size())) return false;
    if (a == b) return true;
    if (b > c && d > a) return false;
    std::swap_ranges(left.begin()+a, left.begin()+b, left.begin()+c);
    return true;
}
#ifndef OWNED
extern "C" __attribute__((noinline)) bool xatu_copy(Bank& vec, Word a, Word b, Word c) {
    if (a > b || b > vec.size() || c > vec.size() || b-a > vec.size()-c) return false;
    if (a != b && a != c) std::memmove(vec.data()+c, vec.data()+a, (b-a)*sizeof(Word));
    return true;
}
#endif
static Bank bank(Word n, Word base, bool same) {
    Bank values;
    values.reserve(n);
    for (Word i=0; i<n; ++i) values.emplace_back(same ? (base+i)&3 : base+i);
    return values;
}
static Word drain(Bank& values, Word h) {
    while (!values.empty()) {
        h = h*33 + tag(values.back());
        values.pop_back();
    }
    return h;
}
extern "C" bool vive_ranges(Word n, Word m, Word a, Word b, Word c, Word d,
                           Word mode, Word same, Word* result) {
#ifdef TIMED_RANGES
    if (n == UINT64_MAX) return slice_clock_elapsed(m, result);
#endif
    auto left = bank(n, 0, same);
    auto right = bank(m, 32, same);
    bool ok;
#ifdef TIMED_RANGES
    slice_clock_begin(0);
#endif
    if (mode == 0) ok = xatu_separate(left, a, b, right, c, d);
    else if (mode == 1) ok = xatu_disjoint(left, a, b, c, d);
#ifndef OWNED
    else ok = xatu_copy(left, a, b, c);
#else
    else return false;
#endif
#ifdef TIMED_RANGES
    slice_clock_end(0);
#endif
    *result = drain(right, drain(left, 231+ok)*33 + 999);
    return true;
}
