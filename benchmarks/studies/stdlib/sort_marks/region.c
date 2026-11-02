#include <stdbool.h>
#include <stdint.h>
#include <valgrind/callgrind.h>

extern bool __real_sort_clock_begin(uint64_t cut);
extern bool __real_sort_clock_end(uint64_t cut);

bool __wrap_sort_clock_begin(uint64_t cut) {
    bool ok = __real_sort_clock_begin(cut);
    CALLGRIND_START_INSTRUMENTATION;
    return ok;
}

bool __wrap_sort_clock_end(uint64_t cut) {
    CALLGRIND_STOP_INSTRUMENTATION;
    return __real_sort_clock_end(cut);
}
