// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "range.cpp"

using Element = std::conditional_t<OWNER, Owner, Word>;
struct Fixture { std::deque<Element> queue; };

// The existing range comparator also exports the standalone batched native case.
extern "C" bool queue_mark(Word) { return true; }

extern "C" Fixture *state_make(Word n, Word mode) {
    auto *state = new Fixture;
    const Word front = mode & 1 ? n / 4 : 0;
    fill(state->queue, n, front, [front](Word i) { return 33 * (i < front ? front - i - 1 : i) + 7; });
    return state;
}

extern "C" bool state_query(const Fixture *state, Word mode, Word *out) {
    const auto &queue = state->queue;
    *out = queue.empty() ? 7 : query(queue, mode >> 1, queue.size() / 2);
    return true;
}

extern "C" void state_drop(Fixture *state) { delete state; }
