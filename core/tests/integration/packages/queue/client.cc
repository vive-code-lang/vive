#include "queue.h"
#include <cassert>
#include <utility>

int main(int argc, char **) {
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
