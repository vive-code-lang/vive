#include <stdbool.h>
#include <stdint.h>
#include <valgrind/callgrind.h>

bool rotation_meter(uint64_t active) {
    if (active) {
        CALLGRIND_ZERO_STATS;
        CALLGRIND_START_INSTRUMENTATION;
    } else {
        CALLGRIND_STOP_INSTRUMENTATION;
    }
    return true;
}
