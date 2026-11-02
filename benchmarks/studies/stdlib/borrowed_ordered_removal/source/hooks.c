#include <stdbool.h>
#include <stdint.h>
extern void tree_start(void), tree_stop(void);
bool remove_clock_begin(uint64_t mark) { (void)mark; tree_start(); return true; }
bool remove_clock_end(uint64_t mark) { (void)mark; tree_stop(); return true; }
    