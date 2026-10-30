#include <stdbool.h>
#include <stdint.h>
#include <valgrind/callgrind.h>

bool splice_mark(uint64_t active) {
    if (active) { CALLGRIND_START_INSTRUMENTATION; }
    else { CALLGRIND_STOP_INSTRUMENTATION; }
    return true;
}
