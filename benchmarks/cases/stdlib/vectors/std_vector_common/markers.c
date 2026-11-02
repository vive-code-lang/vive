#include <stdbool.h>
#include <stdint.h>

/* The paired driver times whole calls. These satisfy the historical Rust and
   C++ controls' optional instrumentation markers without starting a clock. */
bool rotation_meter(uint64_t active) { (void)active; return true; }
bool splice_mark(uint64_t active) { (void)active; return true; }
void list_start(void) {}
void list_stop(void) {}
bool clone_clock_start(uint64_t mode) { (void)mode; return true; }
bool clone_clock_stop(uint64_t mode) { (void)mode; return true; }
