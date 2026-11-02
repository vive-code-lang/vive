#include <stdbool.h>
#include <stdint.h>

static uint64_t journal[128];
static uint64_t count;
static uint64_t denied;

void reset_hooks(uint64_t fail) { count = 0; denied = fail; }
uint64_t hook_count(void) { return count; }
uint64_t hook_value(uint64_t index) { return journal[index]; }
bool wide_projected(uint64_t point) { journal[count++] = point; return true; }
bool settlement_project(uint64_t point) {
    journal[count++] = point;
    return point != denied;
}
bool settlement_release(uint64_t point) {
    journal[count++] = point | ((uint64_t)1 << 63);
    return true;
}
