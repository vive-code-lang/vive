#include <stdbool.h>
#include <stdint.h>
#include <valgrind/callgrind.h>
static volatile uint64_t observed;
bool text_meter(uint64_t active, uint64_t value) {
    if (active) CALLGRIND_START_INSTRUMENTATION;
    else {
        observed=value;
        CALLGRIND_STOP_INSTRUMENTATION;
    }
    return true;
}
