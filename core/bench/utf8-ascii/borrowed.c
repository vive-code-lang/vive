#include "owner_trace.h"
#include "unit.c"
void ascii_begin(void) { assert(count==0); trace_begin(-1); }
unsigned ascii_end(void) { assert(count==0); return attempts; }
