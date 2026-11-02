#include <valgrind/callgrind.h>
void key_start(void) { CALLGRIND_ZERO_STATS; CALLGRIND_START_INSTRUMENTATION; }
void key_stop(void) { CALLGRIND_STOP_INSTRUMENTATION; }
