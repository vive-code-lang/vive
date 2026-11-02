#include "cost.cpp"

// This benchmark measures the whole lifecycle using the suite clock.
extern "C" void tree_start() {}
extern "C" void tree_stop() {}

extern "C" bool cpp_std_btree_retain(word n, word mode, word *result) {
    return mode == 0 ? vive_measure_map(n, 255, 2, result) : vive_measure_set(n, 85, 2, result);
}
