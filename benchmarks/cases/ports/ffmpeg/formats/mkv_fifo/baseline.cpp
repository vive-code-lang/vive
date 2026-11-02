#include "packet.h"
#include "views.hpp"

static bool store(uint64_t source, uint64_t &node) {
    uint64_t error;
    if (!vmqd_allocate(&node)) return false;
    if (vmqd_fill(node, source, &error)) return true;
    vmqd_cancel(node);
    return false;
}

extern "C" bool cpp_mkv_fifo(uint64_t a, uint64_t b, uint64_t x, uint64_t y, uint64_t *moved) {
    if (!format::admit(format::out(moved))) return false;
    uint64_t first, second, next;
    if (!store(a, first)) return false;
    if (!store(b, second)) {
        vmqd_release(first, &next);
        return false;
    }
    vmqd_link(first, second);
    vmqd_take(first, x, &next);
    vmqd_take(next, y, &next);
    *moved = 2;
    return true;
}
