#include "owner_trace.h"
static size_t input_allocation;
static void *observe_resize(void *old, size_t size) {
    if (!attempts) input_allocation = size;
    return move(old, size);
}
#undef VV_REALLOC
#define VV_REALLOC observe_resize
#include "unit.c"
size_t utf16_input_bytes(void) { return input_allocation; }
void utf16_test_begin(int deny_index) { assert(count==0); input_allocation=0; trace_begin(deny_index); }
uint32_t utf16_test_end(void) { assert(count==0); return attempts; }
