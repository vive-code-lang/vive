#include "word_ring.hpp"

using namespace queue_control;
extern "C" bool queue_mark(Word);
static Ring<Word> build(Word n, Word wrapped) {
    Ring<Word> q(n);
    for (Word i = 1; i <= n; ++i) {
        if (wrapped && !(i & 1)) q.push_front(i); else q.push_back(i);
    }
    return q;
}
static Word fold(Ring<Word> &queue) {
    Word h = 7;
    while (queue.size()) h = h * 33 + queue.pop_front();
    return h;
}
extern "C" bool run_walk(Word n, Word wrapped, Word interior, Word direction, Word *out) {
    auto queue = build(n, wrapped);
    queue_mark(1);
    Word left = interior ? n / 4 : 0, right = n - left, step = 0;
    while (left < right) {
        const bool back = direction == 1 || (direction == 2 && (step & 1));
        queue[back ? --right : left++] += ++step;
    }
    queue_mark(0); *out = fold(queue); return true;
}
extern "C" bool run_mutable_runs(Word n, Word wrapped, Word stride, Word reverse, Word *out) {
    auto queue = build(n, wrapped);
    queue_mark(1);
    const Word first = queue.first_run();
    for (Word turn = 0; turn < 2; ++turn) {
        const bool second = turn ^ reverse;
        const Word offset = second ? first : 0, length = second ? n - first : first;
        for (Word i = 0; i < length; i += stride) queue[offset + i] += i + 1;
    }
    queue_mark(0); *out = fold(queue); return true;
}
extern "C" bool run_contiguous(Word capacity, Word n, Word front, Word *out) {
    Ring<Word> queue(capacity);
    for (Word i = 0; i < n; ++i) {
        if (i < front) queue.push_front(i + 1); else queue.push_back(i + 1);
    }
    queue_mark(1); queue.make_contiguous(); queue_mark(0);
    *out = fold(queue); return true;
}
