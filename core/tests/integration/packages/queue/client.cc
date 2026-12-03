#include "queue.h"
#include <cassert>

int main() {
    vv_slot_state queue{};
    uint64_t value = 0;
    for (unsigned i = 0; i < 17; ++i)
        assert(vive_queue(&queue, 1, i, &value));
    for (unsigned i = 0; i < 17; ++i)
        assert(vive_queue(&queue, 0, 0, &value) && value == i);
    assert(!vive_queue(&queue, 0, 0, &value) && value == 16);
    assert(vive_queue(&queue, 1, 42, &value));
    vv_slot_state_dispose(&queue);
}
