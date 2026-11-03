#include <stdbool.h>
#include <stdint.h>

extern bool queue_mark(uint64_t active);

bool wrap_words_mark(uint64_t phase, uint64_t boundary) {
    if (boundary == phase) return queue_mark(1);
    if (boundary == phase + 1) return queue_mark(0);
    return true;
}
