#include "queue.h"
#include <cassert>
#include <initializer_list>
#include <utility>

static void check_pair() {
    vive::slot_state left, right, notes;
    uint64_t out = 99;
    auto append = [&](uint64_t mode, uint64_t value) {
        return vive_append_pair(mode, left.get(), value, notes.get(), right.get(), &out);
    };
    assert(!vive_append_pair(0, left.get(), 10, notes.get(), left.get(), &out));
    assert(!left.get()->drop && !notes.get()->drop);
    assert(!vive_take_note(right.get(), &out));
    assert(!append(0, 10) && out == 99);
    assert(!left.get()->drop && !notes.get()->drop);
    right.reset();

    assert(append(0, 10) && out == 21);
    assert(vive_take_note(notes.get(), &out) && out == 10);
    assert(!append(1, 20) && out == 10);
    assert(vive_take_note(notes.get(), &out) && out == 20);
    for (unsigned value : {10, 20}) {
        assert(vive_pop(left.get(), &out) && out == value);
        assert(vive_pop(right.get(), &out) && out == value + 1);
    }

    assert(!append(2, 30) && out == 21);
    for (auto *s : {&left, &right, &notes}) {
        assert(s->get()->failed && !s->get()->drop);
        s->reset();
    }
    assert(append(0, 40) && out == 81);
}

int main(int argc, char **) {
    check_pair();
    vive::slot_state queue;
    uint64_t value = 0;
    for (unsigned i = 0; i < 17; ++i)
        assert(vive_queue(queue.get(), 1, i, &value));
    assert(vive_reserve(queue.get(), 2) == (argc == 2));
    assert(!vive_reserve(queue.get(), UINT64_MAX));
    for (unsigned i = 0; i < 17; ++i)
        assert(vive_pop(queue.get(), &value) && value == i);
    assert(!vive_pop(queue.get(), &value) && value == 16);
    assert(vive_queue(queue.get(), 1, 42, &value));
    vive::slot_state saved(std::move(queue));
    assert(vive_queue(queue.get(), 1, 9, &value));
    queue = std::move(saved);
    assert(vive_pop(queue.get(), &value) && value == 42);
    queue.reset();
    assert(vive_queue(queue.get(), 1, 7, &value));
}
