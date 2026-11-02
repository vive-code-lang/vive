#include <cstdint>
#include <deque>
#include <memory>
#include <vector>
#ifdef PERF_AUDIT
extern "C" void perf_alloc(std::uint64_t);
extern "C" void perf_free(std::uint64_t);
extern "C" void perf_state(std::uint64_t, std::uint64_t, std::uint64_t, std::uint64_t, std::uint64_t);
extern "C" void perf_drop(std::uint64_t);
template<class T> struct AuditAllocator {
    using value_type = T;
    AuditAllocator() = default;
    template<class U> AuditAllocator(const AuditAllocator<U>&) {}
    T *allocate(std::size_t n) {
        T *p = std::allocator<T>{}.allocate(n);
        perf_alloc(n * sizeof(T));
        return p;
    }
    void deallocate(T *p, std::size_t n) {
        perf_free(n * sizeof(T));
        std::allocator<T>{}.deallocate(p, n);
    }
    template<class U> bool operator==(const AuditAllocator<U>&) const { return true; }
};
template<class T> using Allocator = AuditAllocator<T>;
#else
template<class T> using Allocator = std::allocator<T>;
#endif

namespace {
using Word = std::uint64_t;
using Owner = std::vector<Word, Allocator<Word>>;
Word fold(Word h, Word x) { return h * 33 + x; }
template<class Q> void state(const Q& q, Word phase) {
#ifdef PERF_AUDIT
    // std::deque exposes size but has no portable physical capacity query.
    perf_state(phase, UINT64_MAX, UINT64_MAX, q.size(), 0);
#else
    (void)q; (void)phase;
#endif
}
void released(Word value) {
#ifdef PERF_AUDIT
    perf_drop(value);
#else
    (void)value;
#endif
}
template<class T, class Make, class Read, class Dispose>
bool run(Word n, Word mode, Make make, Read observe, Dispose dispose, Word *out) {
    std::deque<T, Allocator<T>> q;
    Word h = 0, seen = 0;
    state(q, 0);
    for (Word i = 0; i < n; ++i) {
        T item = make(i);
        state(q, 1);
        if (mode == 5 && (i & 1)) q.push_front(std::move(item));
        else q.push_back(std::move(item));
        state(q, 2);
        Word pushed = i + 1, pops = 0;
        if (mode == 1 && !(pushed & 255)) pops = 256;
        if (mode == 2 && pushed > 1024) pops = 1;
        if (mode == 3 && pushed == n / 2) pops = n / 4;
        for (Word j = 0; j < pops; ++j) {
            state(q, 3);
            T value = std::move(q.front()); q.pop_front();
            state(q, 4);
            h = observe(h, value); ++seen;
        }
    }
    if (mode != 3) {
        for (;;) {
            state(q, 3);
            if (q.empty()) { state(q, 4); break; }
            bool back = mode >= 4 && (seen & 1);
            T value = std::move(back ? q.back() : q.front());
            if (back) q.pop_back(); else q.pop_front();
            state(q, 4);
            h = observe(h, value); ++seen;
        }
    }
    state(q, 5);
    while (!q.empty()) { dispose(q.front()); q.pop_front(); }
    state(q, 6);
    *out = fold(h, seen);
    return true;
}
}
extern "C" bool run_words(Word n, Word mode, Word *out) {
    return run<Word>(n, mode, [](Word x) { return x; }, fold, [](Word) {}, out);
}
extern "C" bool run_owners(Word n, Word mode, Word *out) {
    return run<Owner>(n, mode, [](Word x) { return Owner{x, x ^ 90}; },
        [](Word h, const Owner& x) { released(x[0]); return fold(fold(h, x[0]), x[1]); },
        [](const Owner& x) { released(x[0]); }, out);
}
