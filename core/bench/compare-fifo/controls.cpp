#include <cstdint>
#include <deque>
#include <vector>

namespace {
using Word = std::uint64_t;
using Owner = std::vector<Word>;
Word fold(Word h, Word x) { return h * 33 + x; }

template<class T, class Make, class Read>
bool run(Word n, Word mode, Make make, Read observe, Word *out) {
    std::deque<T> q;
    Word h = 0, seen = 0;
    for (Word i = 0; i < n; ++i) {
        q.push_back(make(i));
        Word pushed = i + 1, pops = 0;
        if (mode == 1 && !(pushed & 255)) pops = 256;
        if (mode == 2 && pushed > 1024) pops = 1;
        if (mode == 3 && pushed == n / 2) pops = n / 4;
        for (Word j = 0; j < pops; ++j) {
            h = observe(h, q.front());
            ++seen;
            q.pop_front();
        }
    }
    while (!q.empty()) {
        if (mode != 3) { h = observe(h, q.front()); ++seen; }
        q.pop_front();
    }
    *out = fold(h, seen);
    return true;
}
}
extern "C" bool run_fifo_words(Word n, Word mode, Word *out) {
    return run<Word>(n, mode, [](Word x) { return x; }, fold, out);
}
extern "C" bool run_fifo_owners(Word n, Word mode, Word *out) {
    return run<Owner>(n, mode, [](Word x) { return Owner{x, x ^ 90}; },
        [](Word h,const Owner& x) { return fold(fold(h,x[0]),x[1]); }, out);
}
