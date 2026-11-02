#include <stdbool.h>
#include <stdint.h>

extern bool queue_mark(uint64_t active);
void tree_start(void) { queue_mark(1); }
void tree_stop(void) { queue_mark(0); }
