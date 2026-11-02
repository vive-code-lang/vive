#include <stdbool.h>
#include <stdint.h>

// Keep the original operation markers at the same call sites. The native
// microbenchmark clocks the whole export; the historical Callgrind driver
// supplies its own implementation to count only the marked operation.
bool text_meter(uint64_t active, uint64_t sample) {
    (void)active;
    (void)sample;
    return true;
}
