#include <valgrind/callgrind.h>
void select_start(void) { CALLGRIND_START_INSTRUMENTATION; }
void select_stop(void) { CALLGRIND_STOP_INSTRUMENTATION; }
