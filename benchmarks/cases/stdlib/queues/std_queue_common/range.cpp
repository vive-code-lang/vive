#include "element.hpp"

using namespace queue_control;
extern "C" bool queue_mark(Word);

template<class T> Word query(const std::deque<T> &q, Word op, Word pivot) {
    Word n = q.size(), a = n / 4, b = a + 1, h = 7;
    if (op == 1) b = a;
    if (op == 3) { a = a > 4 ? a - 4 : 0; b = std::min(n, a + 8); }
    if (op >= 4 && op <= 6) { a = n / 8; b = n - a; }
    if (op == 7) { a = 0; b = n; }
    const Word key = tag(q[pivot]);
    bool back = op == 5;
    while (a < b) {
        const Word rank = tag(q[back ? --b : a++]);
        h = h * 33 + (rank < key ? 0 : rank == key ? 1 : 2);
        if (op == 6) back = !back;
    }
    return h;
}
template<class T> Word run_ranges(Word n, Word mode, Word rounds) {
    const Word front = mode & 1 ? n / 4 : 0;
    std::deque<T> queue;
    fill(queue, n, front, [front](Word i) { return 33 * (i < front ? front - i - 1 : i) + 7; });
    Word h = 0;
    queue_mark(1);
    for (Word i = 0; i < rounds; ++i) h = h * 33 + query(queue, mode >> 1, (37 * i + 19) & (n - 1));
    queue_mark(0);
    return h;
}
extern "C" bool run_range_word(Word n, Word mode, Word rounds, Word *out) { *out = run_ranges<Word>(n, mode, rounds); return true; }
extern "C" bool run_range_owner(Word n, Word mode, Word rounds, Word *out) { *out = run_ranges<Owner>(n, mode, rounds); return true; }
