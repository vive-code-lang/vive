#include <stdbool.h>
#include <stdint.h>
extern bool text_meter(uint64_t, uint64_t);
bool queue_mark(uint64_t active) { return text_meter(active, 0); }
