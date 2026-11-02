#include <valgrind/callgrind.h>

void measure_start(void) { CALLGRIND_START_INSTRUMENTATION; }
void measure_stop(void) { CALLGRIND_STOP_INSTRUMENTATION; }
