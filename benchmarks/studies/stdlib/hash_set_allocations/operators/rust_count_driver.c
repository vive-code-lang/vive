#include "driver.c"

/* The Rust global allocator reports into the original per-input counters. */
bool rust_allocation_request(size_t size) { return allow(size); }
void rust_allocation_release(void) { ++released; }
